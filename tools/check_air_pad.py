# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check controller handling up to the movement-state dispatch on NTSC."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
from random import Random
import sys

from py65.devices.mpu6502 import MPU

from check_air_feed import VERTICAL
from check_nine_probes import CLASSES
from prove_accel import PRG_DIGEST
from replay import read_rom


def trial(cpu, rng, state, pad, previous, spring, small):
    m = cpu.memory
    m[:2048] = rng.randbytes(2048)
    cpu.pc, cpu.sp = 0xb0e9, 0xfd
    cpu.a, cpu.x, cpu.y, cpu.p = rng.randbytes(4)
    cpu.p &= ~cpu.DECIMAL
    m[0x1d], m[0x6fc], m[13], m[0x70e], m[0x754] = state, pad, previous, spring, small
    m[0x704], m[14], m[0x74e] = 0, 8, 1
    fields = (0x1d, 14, 0x704, 0x70a, *VERTICAL)
    before = tuple(m[i] for i in fields)
    takeoff = not state and bool(pad & 128) and not previous and not spring
    saved = m[0x700]
    kind = "slow" if saved < 16 else "medium" if saved < 25 else "fast"
    speed, _, rate = CLASSES[kind]
    expected = (1, 8, 0, rate, m[0xce], 0, speed//256 % 256, 0) if takeoff else before
    checked = []
    for _ in range(192):
        if cpu.pc in (0xb51c, 0xb33e):
            after = tuple(m[i] for i in fields)
            checked.append(cpu.pc)
            if after != expected:
                raise ValueError((hex(cpu.pc), before, expected, after))
            if cpu.pc == 0xb33e:
                if checked != [0xb51c, 0xb33e] or cpu.sp != 0xfb:
                    raise ValueError(("route", checked, cpu.sp))
                return (int(takeoff), *before[3:], *after[3:])
        cpu.step()
    raise ValueError(("missing dispatch", hex(cpu.pc)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--seed", type=int, default=0xb0e9)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rng = Random(args.seed)
    counts = Counter()
    print("seed state pad previous spring small jump rate y frac v f newrate newy newfrac newv newf")
    for fixture in product((0, 1, 2), range(256), (0, 128), (0, 1), (0, 1)):
        try:
            result = trial(cpu, rng, *fixture)
        except ValueError as error:
            raise ValueError((args.seed, fixture)) from error
        print(args.seed, *fixture, *result)
        counts[fixture[0], result[0]] += 1
    print(counts, file=sys.stderr)


if __name__ == "__main__":
    main()
