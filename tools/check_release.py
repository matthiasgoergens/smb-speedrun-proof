# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check forward foot and side exits on synthetic RAM using the World PRG."""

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


def check_index(prg):
    """Run the block caller through the indexed store with a sentinel mode."""
    cpu = MPU()
    m = cpu.memory
    m[0x8000:] = prg
    for load in (m[0xbde0], 7):
        m[0xbde0] = load
        for x in range(256):
            cpu.pc, cpu.x, cpu.sp = 0xbddf, x, 0xfd
            m[0x1b], m[0x1d] = 0, 2
            for _ in range(5):
                cpu.step()
            result = cpu.pc, cpu.x, m[0x1b], m[0x1d]
            expected = (0xb922, 5, 0x2f, 2) if load == 5 else (0xb922, 7, 0, 0x2f)
            if result != expected:
                raise ValueError(("block index", load, x, result))
    print("256 block stores and 256 altered loads passed", file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "maru"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--side", action="store_true",
                        help="check the wider side-probe strip on fresh vertical speeds")
    args = parser.parse_args()
    rom = read_rom(args.rom)
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC PRG")
    check_index(prg)
    ram = snapshot(args.core, rom, args.maru)
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    counts = Counter()
    failures = 0
    print("coin x y speed vy mode origin exit_x exit_y exit_speed exit_mode exit_vy mode86 modef6 mode0a x920 check")
    pixels = range(462 if args.side else 473, 483)
    heights = range(72, 184) if args.side else range(75, 181)
    speeds = (-5, -1, 2, 3) if args.side else (-4, 0, 1, 4)
    for case in product((0, 1), pixels, heights, (-1, 0, 1), speeds, range(4)):
        coin, x, y, speed, vy, mode = case
        trace = {}
        result = observe(cpu, ram, coin, x, y, speed % 256, vy,
                         direction=2, mode=mode, trace=trace)
        modes = [trace.get(pc, -1) for pc in (0xdc86, 0xdcf6, 0xdd0a)]
        index = trace.get(0xb920, -1)
        if index != -1:
            counts["indexed", index] += 1
        if modes[2] != -1:
            counts["compared", len(set(modes)) == 1] += 1
        origin, pos, height, velocity, kind = result
        vertical = cpu.memory[0x9f]
        status = "control"
        if pos > x and origin == "foot" and not args.side:
            ok = (pos == x + 1 and 117 <= height <= 175 and height % 16 >= 5
                  and kind != 0 and vertical < 128 and velocity == 0)
            status = "pass" if ok else "fail"
            failures += int(not ok)
        if pos > x and origin == "side":
            ok = pos == x + 1 and x >= 478 and velocity == 0
            status = "side-pass" if ok else "side-fail"
            failures += int(not ok)
            if kind == 0:
                counts["ground", height] += 1
            elif vertical >= 128:
                counts["rising", height >= 128] += 1
            else:
                counts["other", height] += 1
        counts[origin, pos > x] += 1
        if (index > 5 or (modes[2] != -1 and len(set(modes)) != 1)
                or (origin == "foot" and modes[2] == -1)):
            failures += 1
            status = "trace-fail"
        print(*case, *result, vertical, *modes, index, status)
    print(counts, "failures", failures, file=sys.stderr)
    if failures or not all(counts[key] for key in
                           (("foot", True), ("side", True), ("foot", False))):
        raise SystemExit(1)


if __name__ == "__main__":
    main()
