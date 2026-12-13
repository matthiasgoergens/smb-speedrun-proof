# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check dry jump velocity with independent height changes between calls."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
from random import Random
import sys

from py65.devices.mpu6502 import MPU

from check_bump_fall import call
from check_nine_probes import CLASSES
from prove_accel import PRG_DIGEST
from replay import read_rom


def speed(m):
    return 256*((m[0x9f]+128) % 256-128) + m[0x433]


def trace(cpu, rng, saved, pattern):
    m = cpu.memory
    m[:2048] = rng.randbytes(2048)
    cpu.sp, cpu.x, cpu.p = 0xfd, 0, cpu.UNUSED
    m[0x704], m[0x70e], m[0x1d], m[14] = 0, 0, 0, 8
    m[10], m[13], m[0x700] = 128, 0, saved
    call(cpu, 0xb450, 0xb51c)
    kind = "slow" if saved < 16 else "medium" if saved < 25 else "fast"
    v, first, fall = CLASSES[kind]
    if (speed(m), m[0x709], m[0x70a]) != (v, first, fall):
        raise ValueError(("launch", saved, pattern, speed(m), m[0x709], m[0x70a]))
    for tick in range(64):
        m[0xce], m[0x416], m[12] = rng.randbytes(3)
        start = 256*m[0xce] + m[0x416]
        if tick:
            m[13] = m[10]
            m[10] = rng.randrange(256) if pattern == "random" else (128 if pattern == "hold" else 0)
        call(cpu, 0xb376 if tick else 0xb3ac)
        rate = m[0x709]
        w = v + rate
        if w >= 1024 and w % 256 >= 128:
            w = 1024
        pos = 256*m[0xce] + m[0x416]
        if ((pos, speed(m), m[0x70a]) != ((start+v) % 65536, w, fall)
                or (v >= 0 and rate != fall) or not -1280 <= w
                or not (w <= 1407 or (fall > 128 and 1536 <= w <= 1551))):
            raise ValueError((saved, pattern, tick, start, v, rate, pos, speed(m), m[0x70a]))
        print(saved, pattern, tick, start, v, m[10], m[12], rate, pos, w, fall)
        yield kind, v >= 0
        v = w


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--seed", type=int, default=0xb450)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rng = Random(args.seed)
    print("saved pattern tick start v ab lr rate pos w fall")
    counts = Counter()
    for case in product(range(256), ("hold", "release", "random")):
        counts.update(trace(cpu, rng, *case))
    print(args.seed, counts, file=sys.stderr)


if __name__ == "__main__":
    main()
