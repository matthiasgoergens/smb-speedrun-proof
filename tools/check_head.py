# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the NTSC BumpBlock matcher and JumpEngine with real stack traffic."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


def expected(tile):
    if tile in (0xC1, 0x55, 0x5A):
        return 0xBDD2
    if tile in (0xC0, 0x5F, 0x58, 0x5D):
        return 0xBB38
    if tile in (0x60, 0x59, 0x5E):
        return 0xBDD8
    if tile in (0x56, 0x5B):
        return 0xBDDF
    if tile in (0x57, 0x5C):
        return 0xBDD5
    return 0xBDE7


def observe(prg, tile, carry, sp):
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    cpu.pc, cpu.a, cpu.p, cpu.sp = 0xBDB1, tile, carry, sp
    for _ in range(100):
        pc = cpu.pc
        if pc == 0xBDE7:
            break
        cpu.step()
        if pc == 0x8E16:
            break
    else:
        raise RuntimeError((tile, carry, sp, cpu.pc))
    if cpu.sp != sp:
        raise AssertionError((tile, carry, sp, cpu.sp))
    return cpu.pc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    counts = Counter()
    for tile, carry, sp in product(range(256), range(2), (0, 1, 0xFD)):
        pc = observe(prg, tile, carry, sp)
        if pc != expected(tile):
            raise AssertionError((tile, carry, sp, pc, expected(tile)))
        counts[hex(pc)] += 1
    altered = bytearray(prg)
    altered[0x3DC0] ^= 1
    if observe(altered, 0xC1, 0, 0) != (expected(0xC1) ^ 1):
        raise AssertionError("table mutation missed")
    print(f"{counts.total()} cases matched, one mutation detected", dict(counts))


if __name__ == "__main__":
    main()
