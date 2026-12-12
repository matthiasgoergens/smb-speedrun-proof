# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare the Lean player wrapper with isolated calls to the cartridge code."""

import argparse
import csv
import hashlib
from pathlib import Path

from py65.devices.mpu6502 import MPU

from replay import read_rom


DIGEST = "b92b34cdd69cb1bc98cdad583c7cb5e9cdf81248339528c7ccc758ec0adaaabc"


def call(cpu, entry, page, pixel, fraction, speed, spring):
    ram = cpu.memory
    ram[0x6D], ram[0x86], ram[0x400] = page, pixel, fraction
    ram[0x57], ram[0x70E] = speed, spring
    cpu.x = 0x55
    cpu.p = cpu.UNUSED | (fraction & 1)
    cpu.pc = entry
    cpu.sp = 0xFD
    cpu.stPushWord(0x7FFF)
    for _ in range(64):
        cpu.step()
        if cpu.pc == 0x8000 and cpu.sp == 0xFD:
            return ram[0x6D], ram[0x86], ram[0x400], cpu.a
    raise ValueError("wrapper failed to return")


def check(rom, entry, model):
    cpu = MPU()
    cpu.memory[0x8000:] = read_rom(rom)[16:16 + 32768]
    body = bytes(cpu.memory[entry:entry + 68])
    if hashlib.sha256(body).hexdigest() != DIGEST:
        raise ValueError(f"{rom}: unexpected player wrapper or movement routine")

    seen = set()
    control = None
    with model.open() as source:
        for row in csv.reader(source):
            page, pixel, fraction, speed, spring, *expected = map(int, row)
            inputs = page, pixel, fraction, speed, spring
            observed = call(cpu, entry, *inputs)
            if observed != tuple(expected):
                raise ValueError(f"{rom}: {inputs} gave {observed}, expected {expected}")
            seen.add((speed, fraction, spring))
            if (speed, fraction, spring) == (0, 0, 0):
                control = inputs, tuple(expected)
    if seen != {(s, f, 0) for s in range(256) for f in range(256)} | {
        (s, 0, 255) for s in range(256)
    }:
        raise ValueError("missing or unexpected cases")

    # Replace the CLC immediately before ADC $01 with SEC in memory only.
    cpu.memory[entry + body.index(bytes.fromhex("18 65 01"))] = 0x38
    inputs, baseline = control
    mutated = call(cpu, entry, *inputs)
    if mutated == baseline or mutated != (255, 255, 1, 0):
        raise ValueError("carry mutation did not increase the fraction by one")
    print(f"{rom}: {len(seen)} calls matched, carry mutation detected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("ntsc", type=Path)
    parser.add_argument("pal", type=Path)
    args = parser.parse_args()
    check(args.ntsc, 0xBF09, args.model)
    check(args.pal, 0xBF0E, args.model)
