# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the coin and score digit loops on a local NTSC PRG."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


def observe(cpu, entry, player, digit, modifier):
    cpu.memory[0x0753] = player
    cpu.memory[0x0133:0x013A] = [modifier] * 7
    cpu.memory[0x07D7:0x07F5] = [digit] * 30
    cpu.pc, cpu.sp, cpu.p = entry, 0xFD, cpu.UNUSED
    cpu.a, cpu.x, cpu.y = 0xFF, 0xFF, 0xFF
    indices = []
    carry = borrow = False
    for _ in range(160):
        if cpu.pc == entry + 9:
            if cpu.sp != 0xFD:
                raise ValueError("return stack mismatch")
            return indices, carry, borrow
        if cpu.pc == 0x8F75:
            indices.append(cpu.y)
        elif cpu.pc == 0x8F87:
            borrow = True
        elif cpu.pc == 0x8F91:
            carry = True
        cpu.step()
    raise ValueError((entry, player, digit, modifier, cpu.pc))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    cpu.memory[0x0770] = 1
    for (entry, base), player in product(((0xBC03, 23), (0xBC27, 11)), range(2)):
        high = base + 6 * player
        expected = list(range(high, high - 6, -1))
        paths = Counter()
        for digit, modifier in product(range(256), repeat=2):
            actual, carry, borrow = observe(cpu, entry, player, digit, modifier)
            if actual != expected:
                raise ValueError((entry, player, digit, modifier, actual))
            paths[carry, borrow] += 1
        if not (paths[False, False] and paths[True, False] and paths[False, True]):
            raise ValueError(f"missing branch coverage {paths}")
        print(hex(entry), player, expected, dict(paths))
    cpu.memory[0x0770] = 0
    if observe(cpu, 0xBC03, 0, 0, 0)[0]:
        raise ValueError("title mode wrote digits")
    cpu.memory[0x0770] = 1
    cpu.memory[0xBBFB] = 0x80
    if observe(cpu, 0xBC27, 1, 0, 0)[0] != list(range(128, 122, -1)):
        raise ValueError("table mutation missed")
    print("262144 uniform byte pairs matched, title and mutation controls passed")


if __name__ == "__main__":
    main()
