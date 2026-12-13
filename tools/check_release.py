# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check direct forward foot exits on synthetic RAM using the World PRG."""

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
    failures = 0
    print("coin x y speed vy mode origin exit_x exit_y exit_speed exit_mode exit_vy check")
    for case in product((0, 1), range(473, 483), range(75, 181),
                        (-1, 0, 1), (-4, 0, 1, 4), range(4)):
        coin, x, y, speed, vy, mode = case
        result = observe(cpu, ram, coin, x, y, speed % 256, vy, direction=2, mode=mode)
        origin, pos, height, velocity, kind = result
        vertical = cpu.memory[0x9f]
        status = "control"
        if pos > x and origin == "foot":
            ok = (pos == x + 1 and 117 <= height <= 175 and height % 16 >= 5
                  and kind != 0 and vertical < 128 and velocity == 0)
            status = "pass" if ok else "fail"
            failures += int(not ok)
        counts[origin, pos > x] += 1
        print(*case, *result, vertical, status)
    print(counts, "failures", failures, file=sys.stderr)
    if failures or not all(counts[key] for key in
                           (("foot", True), ("side", True), ("foot", False))):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
