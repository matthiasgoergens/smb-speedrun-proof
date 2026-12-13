"""Check the rising envelope on controller-driven 1-1 jumps.

Run all 66 cold boots, with both ground directions, 0/23/40 run-up
updates and 1..11 held updates. One discrepancy in any ordinary jump
matters. Require slow, medium and fast classes, a fresh edge on A,
the expected ground height and no missed clock updates. Vary other
inputs in flight with a common seeded schedule per hold duration.
The fast jump serves as a distinct launch-speed control.
"""

import argparse
from collections import Counter
import csv
import hashlib
from itertools import product
from pathlib import Path
from random import Random
import sys
import tempfile

from accel_samples import A, B, LEFT, OPENING, RIGHT, START, UP, DOWN, signed
from replay import read_rom, replay
from prove_accel import PRG_DIGEST


def case(core, path, rom, direction, lead, hold, writer):
    boot = [(0, 0)] * OPENING
    boot[39] = (START, 0)
    rng = Random(0xBF59 + hold)
    air = [((A if i < hold else 0) | (rng.randrange(256) & (LEFT | RIGHT | B | UP | DOWN)), 0)
           for i in range(11)]
    pads = boot + [(direction | B, 0)] * lead + air
    states = []

    def record(frame, ram):
        if frame >= OPENING + lead:
            states.append(bytes(ram))

    for _ in replay(core, path, rom, pads, after_frame=record):
        pass
    if len(states) != 12:
        raise ValueError(("frames", len(states)))
    initial = states[0]
    if initial[0x1D] or initial[0xCE] != 176 or initial[0x0D] & 128:
        raise ValueError(("launch", direction, lead, hold))
    mag = initial[0x700]
    if mag < 16:
        name, speed, start, limit, n = "slow", -1024, 32, 112, 9
    elif mag < 25:
        name, speed, start, limit, n = "medium", -1024, 30, 96, 11
    else:
        name, speed, start, limit, n = "fast", -1280, 40, 144, 9
    y = 176 * 256
    for age in range(1, n + 1):
        row = states[age]
        g = row[0x709]
        y, speed = y + speed, speed + g
        got_y = 256 * row[0xCE] + row[0x416]
        got_v = 256 * signed(row[0x9F]) + row[0x433]
        writer.writerow((direction, lead, hold, mag, name, age, air[age-1][0], g,
                         got_y, got_v, y, speed))
        if (row[9] != (initial[9]+age) % 256 or g != (start if age <= hold else limit)
                or (got_y, got_v) != (y, speed) or speed >= 0):
            raise ValueError(("rise", direction, lead, hold, age, g, got_y, got_v, y, speed))
    return name


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    writer = csv.writer(sys.stdout)
    writer.writerow(("direction", "lead", "hold", "speed_byte", "class", "age", "pad",
                     "force", "y", "v", "expected_y", "expected_v"))
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        counts = Counter(case(args.core, path, rom, direction, lead, hold, writer)
                         for direction, lead, hold in product(
                             (RIGHT, LEFT), (0, 23, 40), range(1, 12)))
    print(counts, file=sys.stderr)
    if set(counts) != {"slow", "medium", "fast"}:
        raise ValueError("missing launch class")


if __name__ == "__main__":
    main()
