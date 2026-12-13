# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check whether a leftward landing can follow a forward NTSC foot push.

Prescribe a small-player fall and column 30. Run background collision,
then two player updates. Skip intervening services. In the paired control
restore only the Left bit after the first push. No movie or save state.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_bump_fall import call
from check_dry_history import speed
from check_wall_mask import position
from prove_accel import PRG_DIGEST
from replay import read_rom


def trial(cpu, x, base, tile, pad, restore):
    m = cpu.memory
    m[:2048] = bytes(2048)
    m[0x64e:0x67f:16] = [0x52]*4
    m[0x64e+base-144] = tile
    m[0x71a:0x71e] = [1, 2, 85, 84]
    m[0x755], m[14], m[0x754], m[0x74e] = 128, 8, 1, 1
    m[0x6d], m[0x86], m[0x400] = 1, x-257, 240
    m[0xb5], m[0xce], m[0x9f], m[0x70a] = 1, base-2, 2, 144
    m[0x45], m[0x33], m[0x490], m[0x1d] = 2, 1, 255, 2
    cpu.sp, cpu.x, cpu.y, cpu.a, cpu.p = 0xfd, 0, 0, 0, cpu.UNUSED
    call(cpu, 0xdc64)
    start = position(m)
    if (start, m[0x57], m[0x490]) != (x*256+240, 0, 253):
        raise ValueError(("missing forward correction", x, base, tile, start, m[0x57], m[0x490]))
    if restore:
        m[0x490] |= 2
    mask = m[0x490]
    m[0x6fc] = pad
    call(cpu, 0xb0e9, 0xb12e)
    raw = position(m)
    vx = (m[0x57]+128) % 256-128
    call(cpu, 0xb12e, 0xb15d)
    landed = position(m)
    if (m[0x1d], m[0xce], speed(m)) != (0, base, 0):
        raise ValueError(("missing landing", x, base, tile, pad, restore))
    if raw-start != 16*vx or landed != raw-256*int(vx >= 0):
        raise ValueError(("motion", start, raw, vx, landed))
    if not restore and (vx < 0 or landed-start > -224):
        raise ValueError(("mask failed", x, base, tile, pad, vx, landed-start))
    m[0x6fc] = 129  # A and Right
    call(cpu, 0xb0e9, 0xb15d)
    return mask, vx, raw-start, landed-start, position(m)-landed, speed(m), m[0x1d]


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
    print("x base tile pad restore mask vx raw_dx landing_dx next_dx next_vy next_mode")
    for case in product((472, 473), (144, 160), (0x52, 0x23), range(256), (0, 1)):
        result = trial(cpu, *case)
        print(*case, *result)
        counts[case[-1], result[1] < 0, result[4] > 64] += 1
    if not counts[1, True, True]:
        raise ValueError("no leftward landing followed by a large advance in controls")
    print(dict(counts), file=sys.stderr)


if __name__ == "__main__":
    main()
