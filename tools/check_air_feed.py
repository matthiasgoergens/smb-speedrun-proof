# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise dry NTSC airborne movement from movement dispatch to gravity."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
from random import Random
import sys

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


VERTICAL = (0xce, 0x416, 0x9f, 0x433)


def trial(cpu, rng, state, buttons, speed, fall, mode, timer, spring):
    m = cpu.memory
    m[:2048] = rng.randbytes(2048)
    cpu.pc, cpu.sp = 0xb33e, 0xfd
    cpu.a, cpu.x, cpu.y, cpu.p = rng.randbytes(4)
    cpu.p &= ~cpu.DECIMAL
    m[0x1d], m[0x70b] = state, 0
    m[12], m[14], m[0x704], m[0x70a] = buttons, mode, 0, fall
    m[0x747], m[0x70e] = timer, spring
    m[0x9f], m[0x433] = divmod(speed, 256)
    before = tuple(m[i] for i in VERTICAL)
    expected = 0xbf4c if spring and not timer else 0xbf59
    rate = 40 if mode == 11 else fall
    friction = False
    target = 0xb376 if state == 1 else 0xb36d
    entries = []
    previous = None
    for _ in range(256):
        if cpu.pc in (0xb376, 0xb36d):
            entries.append(cpu.pc)
            if cpu.sp != 0xfd or tuple(m[i] for i in VERTICAL) != before or m[0x70a] != fall:
                raise ValueError(("dispatch", cpu.sp, entries))
        if cpu.pc == 0xb5cc:
            friction = True
        # The movement subroutine also returns through $BF4C.
        if cpu.pc == 0xbf59 or (cpu.pc == 0xbf4c and previous == 0xbf57):
            if entries != [target]:
                raise ValueError(("entries", entries))
            after = tuple(m[i] for i in VERTICAL)
            if (cpu.pc != expected or cpu.sp != 0xfd or cpu.x != 0 or
                    after != before or m[0x709] != rate or friction != bool(buttons)):
                raise ValueError((hex(cpu.pc), cpu.sp, cpu.x, before, after, m[0x709], friction))
            return before[0], before[1], hex(cpu.pc), m[0x709], int(friction)
        previous = cpu.pc
        cpu.step()
    raise ValueError(("no exit", hex(cpu.pc)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--seed", type=int, default=0xb376)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rng = Random(args.seed)
    counts = Counter()
    print("seed state buttons speed fall mode timer spring y frac exit rate friction")
    for fixture in product((1, 2), range(256), (0, 1024, 1391, 1407), (96, 112, 144),
                           (8, 11), (0, 1), (0, 1)):
        try:
            result = trial(cpu, rng, *fixture)
        except ValueError as error:
            raise ValueError((args.seed, fixture)) from error
        print(args.seed, *fixture, *result)
        counts[result[2:]] += 1
    print(counts, file=sys.stderr)


if __name__ == "__main__":
    main()
