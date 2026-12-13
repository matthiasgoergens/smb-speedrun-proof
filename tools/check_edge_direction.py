# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the two direction updates at the nine-move 4-2 boundary.

Start after a prescribed second horizontal move with speed byte two.
Run its direction update, omit the rest of that frame, then run one
player update through collision. Both controls change only $45,
either before acceleration or just before the direction update.
These states are synthetic and need not be reachable from power-on.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_bump_fall import call
from check_wall_mask import position
from prove_accel import PRG_DIGEST
from replay import read_rom


def observe(cpu, height, face, pad, change):
    m = cpu.memory
    m[:2048] = bytes(2048)
    m[0x64e:0x67f:16] = [0x52]*4
    m[0x71a:0x71e] = [1, 2, 85, 84]
    m[0x755], m[14], m[0x754], m[0x74e] = 128, 8, 1, 1
    m[0x6d], m[0x86], m[0x400] = 1, 468-256, 48
    m[0xb5], m[0xce], m[0x9f], m[0x70a] = 1, height, 0, 144
    m[0x45], m[0x33], m[0x490], m[0x1d] = 2, face, 255, 2
    m[0x57], m[0x705], m[0x6fc] = 2, 0, pad
    cpu.sp, cpu.x, cpu.y, cpu.a, cpu.p = 0xfd, 0, 0, 0, cpu.UNUSED
    call(cpu, 0xb141, 0xb14c)
    if m[0x45] != 1:
        raise ValueError(("positive speed did not set Right", m[0x45]))
    if change == 1:
        m[0x45] = 2
    start = position(m)
    call(cpu, 0xb0e9, 0xb141)
    raw = position(m)
    vx = (m[0x57]+128) % 256-128
    if change == 2:
        m[0x45] = 2
    call(cpu, 0xb141, 0xb14c)
    direction = m[0x45]
    call(cpu, 0xb14c, 0xb15d)
    return vx, direction, raw-start, position(m)-raw, position(m)-start


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    counts = Counter()
    print("height face pad change vx direction raw_dx correction total_dx")
    for case in product((120, 136), (1, 2), range(256)):
        baseline = None
        for change in (0, 1, 2):
            row = observe(cpu, *case, change)
            print(*case, change, *row)
            vx, direction, raw, correction, gain = row
            if not change:
                baseline = row
            if change == 2 and (row[0] != baseline[0] or (vx and row != baseline)):
                raise ValueError(("late control mismatch", case, baseline, row))
            if raw != 16*vx or (vx == 0 and direction != (2 if change else 1)):
                raise ValueError(("direction or displacement", case, change, row))
            if gain >= 241 and (not change or vx != 0 or correction != 256):
                raise ValueError(("unexpected rapid move", case, change, row))
            counts[change, vx == 0, gain >= 241] += 1
    print(dict(counts), file=sys.stderr)
    if not counts[1, True, True] or not counts[2, True, True]:
        raise ValueError("no rapid move in the modified-direction control")


if __name__ == "__main__":
    main()
