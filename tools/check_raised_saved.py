"""Check $0700 and $45 on QuickNES at contact and the next five updates.

For each movie and height replay the original suffix, all 64 held A/B
and direction settings, and every two-command prefix with three seeded
edits. Keep opposite directions enabled. Check each frame boundary,
including the contact once per fixture. Fail on a single mismatch for
positive speed bytes. Require a stale running magnitude at speed byte
zero after five held A inputs as a control.
Counts describe the schedules, which share prefixes, not independent
samples of reachable play. Standard output retains individual rows.
"""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice, product
from pathlib import Path
import random
import sys
import tempfile

from check_castle import BOUNDARIES, project, released
from hop_search import PADS, state_api
from replay import read_movie, read_rom, replay


MASKS = tuple(pad | vertical for pad in PADS for vertical in (0, 16, 32, 48))


def schedules(original):
    yield original
    for pad in MASKS:
        yield [pad]*5
    rng = random.Random(0x700)
    for a, b in product(MASKS, repeat=2):
        yield [a, b, *(rng.choice(MASKS) for _ in range(3))]


def fixture(core_path, path, rom, movie, index, height):
    contact = BOUNDARIES[index][1] + (246, 249)[index]
    pads = read_movie(movie, rom)[2:]
    if height == 112:
        pads[contact-11] = (0, 0)
    pending = deque(pads[:contact])
    core = state_api(core_path)
    counts = Counter()
    ram = None

    def capture(frame, view):
        nonlocal ram
        ram = view

    def inputs():
        while pending:
            yield pending.popleft()

    def observe(case, tick, pad):
        x, v, face, state, engine, mode, task = project(ram)
        saved, moving = ram[0x700], ram[0x45]
        row = (index, height, case, tick, pad, ram[0x6fc], x, ram[0xce],
               v, saved, moving, face, state, ram[0x490])
        print(*row)
        if (engine, mode, task) != (8, 1, 3):
            raise ValueError(("not playing", row))
        if tick == 5 and not released(x, v, face):
            raise ValueError(("release", row))
        if v >= 256:
            if (saved, moving) != (v//256, 1):
                raise ValueError(("invariant", row))
            counts["positive"] += 1
        elif v < 0:
            counts["negative"] += 1
        else:
            counts["stale" if saved else "zero"] += 1

    with closing(replay(core_path, path, rom, inputs(), after_frame=capture)) as frames:
        for _ in islice(frames, contact):
            pass
        x, v = project(ram)[:2]
        if not (2419*256 <= x < 2423*256 and 0 <= v < 256 and
                ram[0xce] == height and ram[0x490] & 1 == 0):
            raise ValueError(("contact", x, v, ram[0xce], ram[0x490]))
        observe(-1, 0, pads[contact-1][0])
        root = bytes(ram)
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        original = [pad for pad, _ in pads[contact:contact+5]]
        for case, suffix in enumerate(schedules(original)):
            if not core.retro_unserialize(saved, size) or bytes(ram) != root:
                raise ValueError("restore failed")
            pending.extend((pad, 0) for pad in suffix)
            for tick, pad in enumerate(suffix, 1):
                next(frames)
                observe(case, tick, pad)
            if suffix == [256]*5 and not (ram[0x57] == 0 and ram[0x700] >= 25):
                raise ValueError(("held A control", case, ram[0x57], ram[0x700]))
    if sum(counts.values()) != 1 + 5*(1 + 64 + 4096) or not all(
            counts[k] for k in ("positive", "negative", "stale")):
        raise ValueError(("coverage", counts))
    print(movie.name, height, counts, file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    print("movie height case tick pad filtered x y v saved moving face state mask")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for index, movie in enumerate((args.happy, args.maru)):
            for height in (96, 112):
                fixture(args.core, path, rom, movie, index, height)


if __name__ == "__main__":
    main()
