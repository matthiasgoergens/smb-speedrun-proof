"""Emit NTSC last-room run-up traces from the HappyLee and Maru pipe exits."""

import argparse
from collections import Counter
from contextlib import closing
from pathlib import Path
import random
import sys
import tempfile

from replay import RAM_FIELDS, read_movie, read_rom, replay


LEFT, RIGHT, BOTH = 64, 128, 192
A, B = 256, 1
HORIZON = 252
PRE_DEEP_X = 3155 * 256 + 240
REFERENCES = (("happylee", 1046, 1279), ("maru", 1048, 1284))


def generated(reference):
    # Digital controller bits. Start and Select are excluded to keep the
    # experiment on movement rather than deliberate pause or menu changes.
    for mask in (0, LEFT, RIGHT, BOTH, LEFT | B, RIGHT | B, BOTH | B):
        yield f"hold-{mask}", [mask] * HORIZON
    for lead in (0, LEFT, LEFT | B, RIGHT, RIGHT | B, BOTH, BOTH | B):
        for wait in range(1, 25):
            suffix = (RIGHT | B, RIGHT | A | B)
            for first in suffix:
                yield (
                    f"turn-{lead}-{wait}-{first}",
                    [lead] * wait + [first] + [RIGHT | B] * (HORIZON - wait - 1),
                )
    for launch in range(32):
        for first in (RIGHT | B, LEFT | B, BOTH):
            for duration in (1, 10):
                masks = [first] + [RIGHT | B] * (HORIZON - 1)
                for i in range(launch, launch + duration):
                    masks[i] |= A
                yield f"tap-{launch + 1}-{first}-{duration}", masks
    for seed in range(128):
        rng = random.Random(seed)
        masks = []
        while len(masks) < HORIZON:
            allowed = (0, RIGHT | B, LEFT | B, sum(
                bit for bit in (A, B, LEFT, RIGHT) if rng.getrandbits(1)
            ))
            masks.extend([rng.choice(allowed)] * rng.randint(1, 12))
        yield f"seed-{seed}", masks[:HORIZON]
    # Keep the route's enemy and staircase timings approximately intact
    # while perturbing inputs at both the opening and the late approach.
    for fork in (*range(12), 96, 120, 127, 128, 135, 168, 200, 219, 228):
        for mask in (0, LEFT, RIGHT, RIGHT | B, RIGHT | A | B):
            if mask != reference[fork]:
                pads = reference.copy()
                pads[fork] = mask
                yield f"splice-{fork + 1}-{mask}", pads


def project(row, previous_state):
    x = row["player_page"] * 65536 + row["player_x"] * 256 + row["x_fraction"]
    v = ((row["x_speed"] + 128) % 256 - 128) * 256 + row["force"]
    # The landing call also ran airborne movement if it started airborne.
    air = previous_state != 0 or row["state"] != 0
    kind = "right" if row["face"] == 1 else "jump" if air else "other"
    return x, v, kind


def measure(core, path, rom, name, inputs, root, reference=False):
    previous_state = 0
    with closing(replay(core, path, rom, inputs)) as samples:
        for frame, values in enumerate(samples, start=1):
            if frame < root:
                continue
            row = dict(zip(RAM_FIELDS, values))
            x, v, kind = project(row, previous_state)
            tick = frame - root
            previous_state = row["state"]
            engine = row["engine_subroutine"]
            if tick == 0 and (x, v, kind, row["player_y"], previous_state, engine) != (
                2616 * 256, 0, "right", 144, 0, 8,
            ):
                raise ValueError(f"{name}: unexpected pipe-return root")
            print(name, tick, x, v, kind, inputs[frame - 1][0],
                  row["player_y"], row["state"], row["face"], row["collision_bits"],
                  engine, row["timer_control"], row["game_frame"])
            if reference:
                if frame == len(inputs):
                    if (x, row["player_y"], row["state"], engine) != (PRE_DEEP_X, 161, 1, 8):
                        raise ValueError(f"{name}: unexpected pre-deep endpoint")
                    return "reference", tick
            elif (row["mode"], row["mode_task"], row["world"], row["level"], engine) != (
                1, 3, 0, 0, 8,
            ):
                # Keep the boundary step in the log so a mode change cannot
                # silently hide a divergent motion observation.
                return f"engine-{engine}", tick
            elif x >= PRE_DEEP_X:
                return "end-of-run-up", tick
    return "horizon", len(inputs) - root


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("rom", type=Path)
    parser.add_argument("happylee", type=Path)
    parser.add_argument("maru", type=Path)
    args = parser.parse_args()
    RAM_FIELDS.update(force=0x0705, face=0x33, state=0x1D)
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory(prefix="smb-return-samples-") as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for label, root, endpoint in REFERENCES:
            movie = read_movie(getattr(args, label), rom)
            if len(movie) < endpoint + 2 or any(left or right for left, right in movie[:2]):
                parser.error(f"{label}: expected full movie with two leading neutral rows")
            movie = movie[2:]
            reason, ticks = measure(args.core, path, rom, f"{label}-reference",
                                    movie[:endpoint], root, reference=True)
            print(f"{label}: {reason} {ticks} ticks", file=sys.stderr)
            ends = Counter()
            total = 0
            if any(right for _, right in movie[root:root + HORIZON]):
                parser.error(f"{label}: expected neutral controller 2 in the last room")
            reference = [mask for mask, _ in movie[root:root + HORIZON]]
            for trial, masks in generated(reference):
                inputs = movie[:root] + [(mask, 0) for mask in masks]
                reason, ticks = measure(args.core, path, rom, f"{label}-{trial}", inputs, root)
                ends[reason] += 1
                total += ticks
            print(f"{label}: generated {total} ticks, endings {dict(ends)}", file=sys.stderr)


if __name__ == "__main__":
    main()
