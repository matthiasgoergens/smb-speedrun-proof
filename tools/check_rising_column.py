# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the left side probes with arbitrary RAM, independent of movie data."""

import argparse
import hashlib
from pathlib import Path
from random import Random

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


def probe(cpu, ram, pixel, y, solid):
    m = cpu.memory
    m[:2048] = ram
    m[0x6D], m[0x86] = divmod(pixel, 256)
    m[0xCE], m[0xEB] = y, 14
    for addr in range(0x61D, 0x67E if y >= 168 else 0x66E, 16):
        m[addr] = 0x52 if solid else 0
    cpu.pc, cpu.sp, cpu.x = 0xDD5E, 0xFD, 0
    cpu.a, cpu.y, cpu.p = ram[10], ram[11], ram[12] & ~cpu.DECIMAL
    for _ in range(300):
        if cpu.pc == 0xDD66 and m[0] == 1:
            return "right"
        if cpu.pc == 0xDD9C:
            return "contact"
        cpu.step()
    raise ValueError(("unexpected side exit", pixel, y, solid, hex(cpu.pc)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rng = Random(0xDD5E)
    print("pixel,y,clear,solid")
    for pixel in range(462, 474):
        for y in range(72, 184):
            ram = rng.randbytes(2048)
            clear = probe(cpu, ram, pixel, y, False)
            solid = probe(cpu, ram, pixel, y, True)
            print(pixel, y, clear, solid, sep=",")
            if (clear, solid) != ("right", "contact"):
                raise ValueError(("column mismatch", pixel, y, clear, solid))


if __name__ == "__main__":
    main()
