# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise NTSC post-movement code through the head probe, without a movie."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
from random import Random
import sys

from py65.devices.mpu6502 import MPU

from check_air_feed import VERTICAL
from prove_accel import PRG_DIGEST
from replay import read_rom


def trial(cpu, rng, y, speed, tile, locked, small):
    m = cpu.memory
    m[:2048] = rng.randbytes(2048)
    cpu.pc, cpu.sp = 0xb12e, 0xfd
    cpu.a, cpu.x, cpu.y, cpu.p = rng.randbytes(4)
    cpu.p &= ~cpu.DECIMAL
    m[0x500:0x6a0] = bytes([tile])*0x1a0
    m[0x6d], m[0x86], m[0xb5] = 1, 213, 1
    m[0x71a:0x71e] = [1, 2, 85, 84]
    m[0x723], m[0x755], m[0x785], m[0x6ff], m[0x3a1] = locked, 128, 0, 2, 0
    m[0x716], m[14], m[0x704], m[0x1d] = 0, 8, 0, 1
    m[0x714], m[0x754], m[0x784], m[0x74e] = 0, small, 1, 1
    m[0xce], m[0x9f], m[0x433] = y, (speed//256) % 256, speed % 256
    before = tuple(m[i] for i in VERTICAL)
    probed = hit = False
    for _ in range(1024):
        if cpu.pc in (0xf1d1, 0xf173, 0xf17c) and cpu.y != 0:
            raise ValueError(("sprite index", cpu.pc, cpu.y))
        if cpu.pc == 0xdcc1:
            probed = True
        if cpu.pc == 0xdcf4:
            hit = True
        if cpu.pc in (0xb15d, 0xdd1a, 0xdcf6):
            after = tuple(m[i] for i in VERTICAL)
            if hit and speed >= 0:
                raise ValueError(("descending head hit", before))
            expected = (y, before[1], 1, before[3]) if hit else before
            if after != expected or m[0x775] != (0 if locked else 2):
                raise ValueError(("state", before, after, m[0x775]))
            if (cpu.pc == 0xb15d) != (y >= 207) or cpu.sp != (0xfd if y >= 207 else 0xfb):
                raise ValueError(("exit", hex(cpu.pc), cpu.sp))
            return hex(cpu.pc), int(probed), int(hit), before[1], after[2], m[0x775]
        cpu.step()
    raise ValueError(("no exit", hex(cpu.pc)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--seed", type=int, default=0xb12e)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rng = Random(args.seed)
    counts = Counter()
    print("seed y speed tile locked small exit probed hit frac speed_hi scroll")
    for fixture in product(range(256), (-1, 0, 1024, 1407, 1551), (0, 0x52, 0xc2),
                           (0, 1), (0, 1)):
        try:
            result = trial(cpu, rng, *fixture)
        except ValueError as error:
            raise ValueError((args.seed, fixture)) from error
        print(args.seed, *fixture, *result)
        counts[fixture[1] < 0, result[0], result[1], result[2]] += 1
    if not counts[True, "0xdcf6", 1, 1] or not counts[False, "0xdd1a", 1, 0]:
        raise ValueError(("missing control", counts))
    print(counts, file=sys.stderr)


if __name__ == "__main__":
    main()
