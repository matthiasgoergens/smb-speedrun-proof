# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check NTSC player X at the return from $B000, after updating edges.

Sweep every relative 16-bit X at origin 2308, then cross the two
clamp boundaries with every low origin byte and horizontal command.
Randomise scratch state per fixture. Fail on any pixel or fraction
mismatch. A malformed edge must break the bound by one pixel.
Use --rows to retain each observation.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path
import random

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


def run(cpu, start, stop):
    cpu.pc = start
    for _ in range(128):
        if cpu.pc == stop and cpu.sp == 0xfd:
            return
        cpu.step()
    raise ValueError(("unexpected control flow", start, cpu.pc, cpu.sp))


def cases():
    for dx in range(65536):
        yield 2308, dx, dx % 4, False
    for e, dx, pad in product(range(2048, 2304), range(238, 258), range(4)):
        yield e, dx, pad, False
    yield 2308, 240, 0, True


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--rows", action="store_true")
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    ram = cpu.memory
    ram[0x8000:] = prg
    rng = random.Random(0xb000)
    for n, case in enumerate(cases(), 1):
        e, dx, pad, malformed = case
        ram[:2048] = rng.randbytes(2048)
        cpu.a, cpu.x, cpu.y, flags = rng.randbytes(4)
        cpu.p = (flags | cpu.UNUSED) & ~cpu.DECIMAL
        cpu.sp = 0xfd
        ram[0x71a], ram[0x71c] = divmod(e, 256)
        ram[0x6d], ram[0x86] = divmod((e + dx) % 65536, 256)
        ram[12] = pad
        fraction = ram[0x400]
        run(cpu, 0xb038, 0xb049)
        if ram[0x71b]*256 + ram[0x71d] != e + 255:
            raise ValueError(("right edge", case))
        if malformed:
            ram[0x71d] += 1
        run(cpu, 0xb000, 0xb033)
        result = (ram[0x6d]*256 + ram[0x86] - e) % 65536
        expected = 240 if malformed else min(dx, 239) if dx < 256 else 0
        if args.rows:
            print(*case, fraction, result, ram[0x400])
        if (result, ram[0x400]) != (expected, fraction):
            raise ValueError((case, result, expected, ram[0x400], fraction))
    print(n-1, "consistent cases and one malformed edge passed")


if __name__ == "__main__":
    main()
