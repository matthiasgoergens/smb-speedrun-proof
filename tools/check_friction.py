# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare the Lean ground friction model with isolated cartridge calls."""

import argparse
import csv
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from replay import read_rom


X_PHYSICS = 0xB51C
IMPOSE_FRICTION = 0xB5CC
CONSTANTS = 0xB440
FRICTION_DIGEST = "71967be7e481841b1896805d1070d81477d3910845c6a7eeb41edbd7c395e0f2"
REGIONS = (
    (40, "27f201ebb35ee33ec04e009a2dff661a37e49c10bc350c1ec38d9585fda5b21b",
     "58c416064cab30b76a2be8c55a2da4545ac14aac3ce628cc2a44f2c83b28b0fa"),
    (48, "4f8654e957e90c66f3794c4ebfcdf742348f56e8ba3496846de7b7c641546671",
     "66e07dccc23cff20fa80e9dcd35e50c3a51013ac6ab0b3c0d1e7b85041b96a82"),
)


def call(cpu, entry):
    cpu.pc = entry
    cpu.sp = 0xFD
    cpu.stPushWord(0x7FFF)
    for _ in range(64):
        cpu.step()
        if cpu.pc == 0x8000 and cpu.sp == 0xFD:
            return
    raise ValueError(f"routine at ${entry:04x} failed to return")


def friction(cpu, mode, fast, intro, turn, speed, force, masked):
    ram = cpu.memory
    ram[0x1D] = 0  # Player state is grounded.
    ram[0x74E] = int(mode != 2)
    ram[0x0C] = 1
    ram[0x45] = 1
    ram[0x33] = 2 if turn else 1
    ram[0x0A] = 0x40 if mode == 0 else 0
    ram[0x0783] = 0
    ram[0x0700] = min(speed, 256 - speed)
    ram[0x0703] = fast
    ram[0x0E] = 7 if intro else 8
    ram[0x57] = speed
    ram[0x0705] = force
    ram[0x0490] = 0xFF
    cpu.p = cpu.UNUSED
    call(cpu, X_PHYSICS)
    cpu.a = masked
    call(cpu, IMPOSE_FRICTION)
    return ram[0x57], ram[0x0705]


def check(rom, pal, model):
    cap, physics_digest, constants_digest = REGIONS[pal]
    cpu = MPU()
    cpu.memory[0x8000:] = read_rom(rom)[16:16 + 32768]
    constants = bytes(cpu.memory[CONSTANTS:CONSTANTS + 10])
    physics = bytes(cpu.memory[X_PHYSICS:X_PHYSICS + 112])
    friction_body = bytes(cpu.memory[IMPOSE_FRICTION:IMPOSE_FRICTION + 88])
    for label, data, digest in (
        ("X_Physics", physics, physics_digest),
        ("ImposeFriction", friction_body, FRICTION_DIGEST),
        ("movement tables", constants, constants_digest),
    ):
        if hashlib.sha256(data).hexdigest() != digest:
            raise ValueError(f"{rom}: unexpected {label} fingerprint")

    remaining = set(product(
        range(3), range(2), range(2), range(2),
        (speed % 256 for speed in range(-cap, cap + 1)),
        (0, 1, 127, 255), range(4),
    ))
    count = len(remaining)
    with model.open(newline="") as source:
        for number, row in enumerate(csv.reader(source), start=1):
            region, mode, fast, intro, turn, speed, force, masked, next_speed, next_force = (
                map(int, row)
            )
            if region not in (0, 1):
                raise ValueError(f"{model}:{number}: unexpected region {region}")
            if region != pal:
                continue
            inputs = mode, fast, intro, turn, speed, force, masked
            if inputs not in remaining:
                raise ValueError(f"{model}:{number}: duplicate or unexpected input {inputs}")
            remaining.remove(inputs)
            expected = next_speed, next_force
            observed = friction(cpu, *inputs)
            if observed != expected:
                raise ValueError(f"{rom}: {inputs} gave {observed}, expected {expected}")
    if remaining:
        raise ValueError(f"{rom}: missing {len(remaining)} cases, including {min(remaining)}")

    # Change the CLC before ADC $0702 to SEC. A rightward step from rest
    # should add one extra unit of fractional force and keep the same speed.
    control = 0, 0, 0, 0, 0, 0, 1
    baseline_speed, baseline_force = friction(cpu, *control)
    carry_instruction = friction_body.index(bytes.fromhex("18 6d 02 07"))
    cpu.memory[IMPOSE_FRICTION + carry_instruction] = 0x38
    mutated = friction(cpu, *control)
    if mutated != (baseline_speed, baseline_force + 1):
        raise ValueError(f"{rom}: carry mutation gave {mutated}")
    print(f"{rom}: {count} cases matched, carry mutation detected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("ntsc", type=Path)
    parser.add_argument("pal", type=Path)
    args = parser.parse_args()
    check(args.ntsc, 0, args.model)
    check(args.pal, 1, args.model)
