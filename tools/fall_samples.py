"""Emit NTSC flagpole-approach states for every four-tick direction sequence."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice, product
from pathlib import Path
import sys
import tempfile

from hop_search import state_api
from replay import read_movie, read_rom, replay


DIRECTIONS = (0, 1 << 6, 1 << 7, (1 << 6) | (1 << 7))
TICKS = 4
REFERENCE_X = 3158
ROOTS = (
    ("happylee", 1279, (-528, 10320, 40, 0, 0, 161, 1)),
    ("maru", 1284, (-528, 10464, 40, 0, 0, 161, 1)),
)


def sample(ram):
    x = (ram[0x6D] * 256 + ram[0x86] - REFERENCE_X) * 256 + ram[0x0400]
    speed = (ram[0x57] + 128) % 256 - 128
    velocity = speed * 256 + ram[0x0705]
    return (
        x, velocity, ram[0x0700], int(ram[0x45] == 2), int(ram[0x0490] & 2 == 0),
        ram[0xCE], ram[0x1D],
    )


def measure(core_path, path, rom, label, root, expected_root, movie):
    core = state_api(core_path)
    movie = movie[:root + TICKS]
    baseline_masks = tuple(left for left, right in movie[root:] if right == 0)
    if len(baseline_masks) != TICKS or any(mask not in DIRECTIONS for mask in baseline_masks):
        raise ValueError(f"{label}: reference input is outside the direction alphabet")

    ram = None

    def capture(_, view):
        nonlocal ram
        ram = view

    # Compare the saved reference branch against a fresh power-on replay.
    fresh_reference = []
    for frame, _ in enumerate(replay(core_path, path, rom, movie, after_frame=capture), 1):
        if frame >= root:
            fresh_reference.append(bytes(ram))
    if len(fresh_reference) != TICKS + 1 or sample(fresh_reference[0]) != expected_root:
        raise ValueError(f"{label}: reference did not reach the expected falling state")

    pending = deque(movie[:root])

    def schedule():
        while pending:
            yield pending.popleft()

    landings = Counter()
    max_landing = None
    high_absolute_x = None
    high_absolute_landing_x = None
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as replay_frames:
        for _ in islice(replay_frames, root):
            pass
        if bytes(ram) != fresh_reference[0]:
            raise ValueError(f"{label}: save-run root diverged from reference")
        size = core.retro_serialize_size()
        if not size:
            raise ValueError(f"{label}: core did not provide a save-state size")
        saved = c.create_string_buffer(size)
        if not core.retro_serialize(saved, size):
            raise ValueError(f"{label}: could not save falling root")

        def run(masks):
            if not core.retro_unserialize(saved, size) or bytes(ram) != fresh_reference[0]:
                raise ValueError(f"{label}: could not restore falling root")
            pending.extend((mask, 0) for mask in masks)
            frames = [bytes(ram)]
            for _ in range(TICKS):
                next(replay_frames)
                frames.append(bytes(ram))
            return frames

        if run(baseline_masks) != fresh_reference:
            raise ValueError(f"{label}: restored reference does not match power-on replay")
        for directions in product(range(len(DIRECTIONS)), repeat=TICKS):
            masks = tuple(DIRECTIONS[i] for i in directions)
            frames = run(masks)
            if masks == baseline_masks and frames != fresh_reference:
                raise ValueError(f"{label}: in-search reference mismatch")
            name = label + "-" + "".join(map(str, directions))
            landing = None
            for tick, ram_view in enumerate(frames):
                row = sample(ram_view)
                print(name, tick, *row, ram_view[0x490] & 3,
                      ram_view[0x450], ram_view[0x456],
                      ram_view[0x701] * 256 + ram_view[0x702])
                x, _, absolute, _, _, _, state = row
                if absolute >= 25 and (high_absolute_x is None or x > high_absolute_x):
                    high_absolute_x = x
                if landing is None and state == 0:
                    landing = tick
                    if max_landing is None or x > max_landing:
                        max_landing = x
                    if absolute >= 25 and (
                        high_absolute_landing_x is None or x > high_absolute_landing_x
                    ):
                        high_absolute_landing_x = x
            landings[landing] += 1
        if run(baseline_masks) != fresh_reference:
            raise ValueError(f"{label}: final restored reference mismatch")

    print(
        f"{label}: landing ticks {dict(landings)}, max landing x {max_landing}, "
        f"max x with absolute >= 25 {high_absolute_x}, "
        f"max landing x with absolute >= 25 {high_absolute_landing_x} "
        "(positions in 1/256 pixels relative to x=3158)",
        file=sys.stderr,
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("rom", type=Path)
    parser.add_argument("happylee", type=Path)
    parser.add_argument("maru", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    try:
        with tempfile.TemporaryDirectory(prefix="smb-fall-samples-") as directory:
            path = Path(directory) / "game.nes"
            path.write_bytes(rom)
            for label, root, expected_root in ROOTS:
                movie = read_movie(getattr(args, label), rom)
                if len(movie) < root + TICKS + 2 or any(left or right for left, right in movie[:2]):
                    raise ValueError(f"{label}: expected full movie with two leading neutral rows")
                measure(args.core, path, rom, label, root, expected_root, movie[2:])
    except ValueError as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
