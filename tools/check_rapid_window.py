# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the ten-probe argument on synthetic NTSC collision and gravity states."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_raised_turns import run_to
from prove_accel import PRG_DIGEST
from replay import read_rom


def check_sides(cpu):
    m = cpu.memory
    counts = Counter()
    for x, y in product(range(461, 479), range(72, 184)):
        m[:2048] = bytes(2048)
        m[0x500:0x6a0] = bytes([0x52])*0x1a0
        for cell in range(0x61d, 0x67e if y >= 168 else 0x66e, 16):
            m[cell] = 0
        m[0x6d], m[0x86], m[0xce], m[0xeb] = 1, x-256, y, 14
        cpu.pc, cpu.x, cpu.sp, cpu.p = 0xdd5e, 0, 0xfd, cpu.UNUSED
        for _ in range(512):
            if cpu.pc == 0xdd9c or (cpu.pc == 0xdd66 and m[0] == 1):
                break
            cpu.step()
        else:
            raise ValueError(("side timeout", x, y, cpu.pc))
        clear = cpu.pc == 0xdd66
        print("side", x, y, hex(cpu.pc), m[0])
        if clear != (462 <= x < 478) or cpu.sp != 0xfd:
            raise ValueError(("side", x, y, clear, cpu.sp))
        counts["clear" if clear else "solid"] += 1
    return counts


def check_offset(cpu):
    m = cpu.memory
    for y in range(256):
        m[:2048] = bytes(2048)
        m[0xce], m[0x86], m[4] = y, y ^ 15, 255
        cpu.pc, cpu.sp, cpu.x, cpu.p = 0xe421, 0xfd, 0, cpu.UNUSED
        cpu.stPushWord(0x7fff)
        cpu.stPush(0)
        run_to(cpu, 0x8000)
        cpu.pc, cpu.x = 0xdd37, 1
        for _ in range(3):
            cpu.step()
        print("offset", y, m[4], hex(cpu.pc))
        if (m[4], cpu.pc, cpu.sp) != (y % 16, 0xdd3d if y % 16 >= 5 else 0xdd44, 0xfd):
            raise ValueError(("offset", y, m[4], cpu.pc, cpu.sp))


def check_carry(cpu):
    m = cpu.memory
    counts = Counter()
    for speed, g in product(range(1281, 1408), (96, 112, 144)):
        for frac in range(1536-speed, 256):
            m[:2048] = bytes(2048)
            m[0xb5], m[0xce], m[0x416] = 1, 127, frac
            m[0x9f], m[0x433], m[0x709] = speed//256, speed % 256, g
            y, v = 127*256+frac, speed
            positions = []
            for _ in range(4):
                cpu.pc, cpu.sp, cpu.p = 0xbf4d, 0xfd, cpu.UNUSED
                cpu.stPushWord(0x7fff)
                run_to(cpu, 0x8000)
                y += v
                v += g
                if v >= 1024 and v % 256 >= 128:
                    v = 1024
                actual = 256*m[0xce]+m[0x416], 256*m[0x9f]+m[0x433]
                if actual != (y, v) or m[0xb5] != 1 or cpu.sp != 0xfd:
                    raise ValueError(("integrator", speed, frac, g, actual, y, v))
                positions.append(actual)
            covered = all(w <= 1407 for _, w in positions[:3])
            print("carry", speed, frac, g, int(covered), *(z for pair in positions for z in pair))
            if positions[0][0]//256 != 133:
                raise ValueError(("missing skip", speed, frac, g))
            if covered and (1024 not in (positions[0][1], positions[1][1]) or positions[3][0] % 4096 >= 1280):
                raise ValueError(("missed landing offsets", speed, frac, g, positions))
            counts["covered" if covered else "outside"] += 1
    return counts


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    print(check_sides(cpu), file=sys.stderr)
    check_offset(cpu)
    print(check_carry(cpu), file=sys.stderr)


if __name__ == "__main__":
    main()
