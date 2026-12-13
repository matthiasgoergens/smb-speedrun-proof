# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the support needed for a forward push after a top landing."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_coast_side import collision, snapshot
from prove_accel import PRG_DIGEST
from replay import read_rom


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    ram = snapshot(args.core, rom, args.maru)
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    counts = Counter()
    print("x direction vy y dx supported")
    for case in product(range(473, 484), (1, 2), (0, 255), range(72, 129)):
        x, direction, vy, y = case
        dx = collision(cpu, ram, 0, *case)
        supported = y >= 120 or (y >= 117 and vy == 0)
        print(*case, dx, int(supported))
        counts[supported, dx] += 1
        # Grounded height and the only rising heights at side contact.
        # Include the far side as a positive control for a forward push.
        if x <= 482 and (y == 128 or (120 <= y <= 124 and vy == 255)):
            expected = -1 if x < 478 else 1
            if dx != expected:
                raise ValueError(f"case {case} moved {dx}, expected {expected}")
    print(sorted(counts.items()), file=sys.stderr)
    if counts[False, 1] or not counts[True, 1]:
        raise ValueError("unexpected push or insensitive control")


if __name__ == "__main__":
    main()
