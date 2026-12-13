# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the landing and side probes used by the local drift proof."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_wall_descent import observe, snapshot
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
        parser.error("expected World NTSC PRG")
    ram = snapshot(args.core, rom, args.maru)
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    counts = Counter()
    print("coin x y speed vy direction origin exit_x exit_y exit_speed mode exit_vy test ok")
    for case in product((0, 1), range(468, 484), range(112, 121), (-1, 0, 1),
                        range(-5, 6), (1, 2)):
        coin, x, y, speed, vy, direction = case
        result = observe(cpu, ram, coin, x, y, speed % 256, vy, direction=direction)
        origin, pos, height, velocity, mode = result
        vertical = cpu.memory[0x9f]
        test, ok = "control", True
        if 469 <= x and 113 <= y <= 116 and vy >= 0:
            test, ok = "snap", height == 112 and mode == 0
        elif 469 <= x and 113 <= y <= 119 and vy < 0:
            test, ok = "rise", pos <= x and height == y and vertical >= 128
        elif 478 <= x and y == 120 and vy < 0 and speed < 0:
            test, ok = "edge", pos == x + 1 and origin == "side" and velocity == 0
        elif x == 468 and y >= 117 and vy >= 0 and speed < 0 and direction == 2:
            test, ok = "entry", pos == 469 and origin == "foot" and velocity == 0
        counts[test, ok] += 1
        print(*case, *result, vertical, test, int(ok))
    for case in product((0, 1), range(469, 475), (144, 160, 176), (-1, 0, 1),
                        (-4, -5), (1, 2)):
        coin, x, base, speed, vy, direction = case
        y = base + vy
        result = observe(cpu, ram, coin, x, y, speed % 256, vy, direction=direction)
        vertical = cpu.memory[0x9f]
        test = "free" if x < 472 else "brick"
        ok = (vertical >= 128) == (x < 472)
        counts[test, ok] += 1
        print(coin, x, y, speed, vy, direction, *result, vertical, test, int(ok))
    print(counts, file=sys.stderr)
    if any(not ok for _, ok in counts) or not all(counts[key, True] for key in
                                                  ("snap", "rise", "edge", "entry", "free", "brick")):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
