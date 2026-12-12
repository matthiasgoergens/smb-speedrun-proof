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
SPEED, FORCE, ABSOLUTE = 0x57, 0x0705, 0x0700
COLLISION = 0x0490
REGIONS = (
    (40, "27f201ebb35ee33ec04e009a2dff661a37e49c10bc350c1ec38d9585fda5b21b",
     "58c416064cab30b76a2be8c55a2da4545ac14aac3ce628cc2a44f2c83b28b0fa"),
    (48, "4f8654e957e90c66f3794c4ebfcdf742348f56e8ba3496846de7b7c641546671",
     "66e07dccc23cff20fa80e9dcd35e50c3a51013ac6ab0b3c0d1e7b85041b96a82"),
)


class Memory(list):
    def __init__(self, prg):
        super().__init__([0] * 0x8000 + list(prg))
        self.writes = []

    def __setitem__(self, key, value):
        super().__setitem__(key, value)
        self.writes.append((key, value))


def call(cpu, entry):
    cpu.pc = entry
    cpu.sp = 0xFD
    cpu.stPushWord(0x7FFF)
    cpu.memory.writes.clear()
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


def seed_physics(tables, pal, mode, running, intro, turn, speed):
    magnitude = min(speed, 256 - speed)
    fast = running or magnitude >= (39 if pal else 33)
    index = 0 if mode == 0 else 2 if fast else 1
    adder = (tables[7 + index] + (256 if pal else 0)) << turn
    return tables[mode], tables[6 if intro else 3 + mode], adder


def isolated(cpu, physics, speed, force, pad, collision, carry=False):
    left, right, adder = physics
    ram = cpu.memory
    ram[0x0450], ram[0x0456] = left, right
    ram[0x0701], ram[0x0702] = divmod(adder, 256)
    ram[SPEED], ram[FORCE] = speed, force
    ram[ABSOLUTE] = 0xA5
    ram[COLLISION] = collision
    cpu.a = pad
    cpu.p = cpu.UNUSED | (cpu.CARRY if carry else 0)
    call(cpu, IMPOSE_FRICTION)
    writes = ram.writes
    # The synthetic return address was pushed before write recording.
    # The routine must leave all RAM other than these three bytes alone.
    if not writes or writes[-1] != (ABSOLUTE, ram[ABSOLUTE]) or any(
        address not in (SPEED, FORCE) for address, _ in writes[:-1]
    ):
        raise ValueError(f"unexpected isolated friction writes {writes}")
    return ram[SPEED], ram[FORCE], ram[ABSOLUTE], cpu.a


def mutation_controls(cpu, body, tables, pal):
    physics = seed_physics(tables, pal, 0, 0, 0, 0, 0)
    fraction = physics[2] % 256
    controls = (
        # Force a spurious carry into the high byte of ADC.
        ("18 6d 02 07", 0x38, 255 - fraction, 1, 0xFF, True, "carry"),
        # Force a spurious borrow into the high byte of SBC.
        ("38 ed 02 07", 0x18, fraction, 2, 0xFF, False, "borrow"),
        # Test bit 7 in place of bit 0, reversing the decision for L+R.
        ("4a 90 1e", 0x0A, 0, 3, 0xFF, False, "direction bit"),
        # OR in place of AND retains motion blocked by collision.
        ("2d 90 04", 0x0D, 0, 1, 2, False, "collision mask"),
    )
    for code, opcode, force, pad, collision, carry, label in controls:
        match = body.index(bytes.fromhex(code))
        address = IMPOSE_FRICTION + match
        args = physics, 0, force, pad, collision, carry
        baseline = isolated(cpu, *args)
        original = cpu.memory[address]
        cpu.memory[address] = opcode
        try:
            mutated = isolated(cpu, *args)
        finally:
            cpu.memory[address] = original
        if mutated == baseline:
            raise ValueError(f"{label} mutation did not change the result")
        if label == "carry" and mutated[:2] != ((baseline[0] + 1) % 256, 0):
            raise ValueError(f"carry mutation did not propagate into speed: {mutated}")
        if label == "borrow" and mutated[:2] != ((baseline[0] - 1) % 256, 255):
            raise ValueError(f"borrow mutation did not propagate into speed: {mutated}")
    return len(controls)


def check(rom, pal, model):
    cap, physics_digest, constants_digest = REGIONS[pal]
    cpu = MPU(memory=Memory(read_rom(rom)[16:16 + 32768]))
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
    isolated_count = 0
    raw_masks = {
        mask: [(pad, collision) for pad, collision in product(range(4), repeat=2)
               if pad & collision == mask]
        for mask in range(4)
    }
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
            p = seed_physics(constants, pal, mode, fast, intro, turn, speed)
            magnitude = min(next_speed, 256 - next_speed)
            isolated_expected = next_speed, next_force, magnitude, magnitude
            for pad, collision in raw_masks[masked]:
                # Exercise high collision bits with normal lateral input, and
                # high input bits with a collision byte that filters them out.
                for raw, flags, carry in ((pad, collision | 0xFC, True),
                                          (pad | 0xA0, collision, False)):
                    result = isolated(cpu, p, speed, force, raw, flags, carry)
                    if result != isolated_expected:
                        raise ValueError(
                            f"{rom}: isolated {inputs}, pad {raw}, collision {flags}, "
                            f"carry {carry}: ROM {result}, Lean {isolated_expected}"
                        )
                    isolated_count += 1
    if remaining:
        raise ValueError(f"{rom}: missing {len(remaining)} cases, including {min(remaining)}")

    controls = mutation_controls(cpu, friction_body, constants, pal)
    print(f"{rom}: {count} selector-plus-friction cases and {isolated_count} isolated calls "
          f"matched Lean; {controls} mutation controls detected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("model", type=Path)
    parser.add_argument("ntsc", type=Path)
    parser.add_argument("pal", type=Path)
    args = parser.parse_args()
    check(args.ntsc, 0, args.model)
    check(args.pal, 1, args.model)
