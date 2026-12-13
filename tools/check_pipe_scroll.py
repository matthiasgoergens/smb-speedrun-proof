# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise pipe scroll branches on synthetic CPU states, including page carry."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
from random import Random

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


def execute(cpu, rng, pc, stops):
    cpu.pc, cpu.sp = pc, 0xfd
    cpu.a, cpu.x, cpu.y, cpu.p = rng.randbytes(4)
    cpu.p &= ~cpu.DECIMAL
    for _ in range(64):
        if cpu.pc in stops:
            return cpu.pc
        cpu.step()
    raise ValueError(("timeout", hex(cpu.pc)))


def scroll(cpu, rng, edge, saved, screen, lock, timer, platform):
    m = cpu.memory
    m[:2048] = rng.randbytes(2048)
    m[0x71a], m[0x71c] = divmod(edge, 256)
    m[0x6ff], m[0x755], m[0x723], m[0x785], m[0x3a1] = saved, screen, lock, timer, platform
    y = m[0xce]
    end = execute(cpu, rng, 0xb1e5, (0xafe2, 0xb000))
    d = (saved + platform) % 256
    dy = 0
    if not (lock or timer) and screen >= 80 and 1 <= d <= 128:
        dy = d - int(screen < 112 and d >= 2)
    observed = (end, m[0x6ff], m[0x775], 256*m[0x71a]+m[0x71c], m[0xce])
    expected = (0xafe2 if dy else 0xb000, d, dy, (edge+dy) % 65536, (y+1) % 256)
    if observed != expected:
        raise ValueError((edge, saved, screen, lock, timer, platform, observed, expected))
    return bool(dy)


def move(cpu, rng, air, speed, fraction):
    m = cpu.memory
    m[:2048] = rng.randbytes(2048)
    m[0x6d], m[0x86], m[0x400], m[0x57], m[0x70e] = 4, 255, fraction, speed, 0
    pc = 0xb3b3 if air else 0xb366
    execute(cpu, rng, pc, (pc+6,))
    delta, low = divmod(fraction + 16*speed, 256)
    actual = (256*m[0x6d]+m[0x86], m[0x400], m[0x6ff])
    if actual != (1279+delta, low, delta):
        raise ValueError((air, speed, fraction, actual))
    return delta


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected World NTSC PRG")
    cpu = MPU()
    cpu.memory[32768:] = prg
    rng = Random(0xb1e5)
    for air in (False, True):
        print("air", air, Counter(move(cpu, rng, air, speed, fraction)
                                  for speed, fraction in product(range(16), range(256))))
    print("all byte pairs", Counter(scroll(cpu, rng, 0x4ff, d, x, 0, 0, 0)
                                    for d, x in product(range(256), repeat=2)))
    for lock, timer, platform in [(1, 0, 0), (0, 1, 0), (0, 0, 255)]:
        print(lock, timer, platform, Counter(
            scroll(cpu, rng, 1216, d, x, lock, timer, platform)
            for d, x in product(range(1, 4), range(256))))


if __name__ == "__main__":
    main()
