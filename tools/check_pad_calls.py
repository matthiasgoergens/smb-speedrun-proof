# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the NTSC game's input split and movement direction update with py65."""

import argparse
from itertools import product
import hashlib
from pathlib import Path

from py65.devices.mpu6502 import MPU

from replay import read_rom


PRG_DIGEST = "5374abb64cfb9b5d961856c60166cedc55859164cf2b8867730e144fa2bdd594"
PAD_ENTRY, PAD_STOP = 0xB0E9, 0xB12B
DIR_ENTRY, DIR_STOP = 0xB141, 0xB14C
SAVED, AB, UD, LR = 0x06FC, 0x0A, 0x0B, 0x0C
DIRECTION = 0x45


class Memory(list):
    def __init__(self, prg):
        super().__init__([0] * 0x8000 + list(prg))
        self.writes = []

    def __setitem__(self, key, value):
        self.writes.append((key, value))
        super().__setitem__(key, value)


def execute(cpu, entry, stop):
    ram = cpu.memory
    ram.writes.clear()
    cpu.pc = entry
    cpu.sp = 0xFD
    cpu.p = cpu.UNUSED | cpu.CARRY | cpu.NEGATIVE
    for _ in range(32):
        cpu.step()
        if cpu.pc == stop:
            if cpu.sp != 0xFD:
                raise ValueError(f"routine at 0x{entry:04x} changed the stack pointer")
            return tuple(ram.writes)
    raise ValueError(f"routine at 0x{entry:04x} missed stop 0x{stop:04x}")


def pad_call(cpu, pad, player_state, engine, area, y_page, y):
    ram = cpu.memory
    ram[SAVED] = pad
    ram[AB], ram[UD], ram[LR] = 0xA5, 0x5A, 0xFF
    ram[0x1D], ram[0x0E], ram[0x074E], ram[0xB5], ram[0xCE] = (
        player_state, engine, area, y_page, y
    )
    writes = execute(cpu, PAD_ENTRY, PAD_STOP)
    return (ram[SAVED], ram[AB], ram[UD], ram[LR]), writes


def pad_expected(pad, player_state, engine, area, y_page, y):
    if engine == 11:
        return (pad, 0xA5, 0x5A, 0xFF), ()
    writes = []
    if area == 0 and (y_page != 1 or y >= 0xD0):
        pad = 0
        writes.append((SAVED, pad))
    ab, ud, lr = pad & 0xC0, pad & 0x0C, pad & 3
    writes.extend(((AB, ab), (LR, lr), (UD, ud)))
    if player_state == 0 and ud & 4 and lr:
        ud = lr = 0
        writes.extend(((LR, lr), (UD, ud)))
    return (pad, ab, ud, lr), tuple(writes)


def direction_call(cpu, speed, previous):
    ram = cpu.memory
    ram[0x57], ram[DIRECTION] = speed, previous
    ram[0x0705] = 0xA5
    writes = execute(cpu, DIR_ENTRY, DIR_STOP)
    return ram[DIRECTION], writes


def direction_expected(speed, previous):
    if speed == 0:
        return previous, ()
    direction = 1 if speed < 128 else 2
    return direction, ((DIRECTION, direction),)


def check_controls(cpu):
    controls = (
        # Change the LR mask and the Down test independently.
        (0xB10F, 3, 1, pad_call, pad_expected, (2, 0, 8, 1, 1, 176)),
        (0xB11A, 4, 0, pad_call, pad_expected, (5, 0, 8, 1, 1, 176)),
        # Bypass the bypass and move the water cutoff by one.
        (0xB0EC, 11, 12, pad_call, pad_expected, (3, 0, 11, 1, 1, 176)),
        (0xB0FC, 0xD0, 0xD1, pad_call, pad_expected, (3, 0, 8, 0, 1, 0xD0)),
        # Invert the sign branch and the zero-speed branch independently.
        (0xB147, 0x10, 0x30, direction_call, direction_expected, (255, 3)),
        (0xB145, 0xF0, 0xD0, direction_call, direction_expected, (0, 3)),
    )
    for address, original, mutation, call, expected, case in controls:
        ram = cpu.memory
        if ram[address] != original:
            raise ValueError(f"unexpected opcode or operand at 0x{address:04x}")
        if call(cpu, *case) != expected(*case):
            raise ValueError(f"unmodified control disagrees at 0x{address:04x}")
        ram[address] = mutation
        try:
            changed = call(cpu, *case)
        finally:
            ram[address] = original
        if changed == expected(*case):
            raise ValueError(f"mutation at 0x{address:04x} went undetected")
    return len(controls)


def check(rom):
    prg = read_rom(rom)[16:16 + 32768]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError(f"{rom}: unexpected NTSC PRG fingerprint")
    cpu = MPU(memory=Memory(prg))
    # Ordinary, death bypass and every water gate at both sides of its
    # height/page comparisons. Other engine values share the ordinary body.
    environments = [(engine, area, 1, 176) for engine, area in product(
        (0, 2, 3, 7, 8, 9, 10, 12, 255), (1, 2, 3)
    )]
    environments += [
        (engine, 0, page, y)
        for engine, page, y in product((8, 11), (0, 1, 2, 255), (0, 0xCF, 0xD0, 255))
    ]
    environments += [(11, 1, 1, 176)]
    pad_count = 0
    for pad, player_state, (engine, area, page, y) in product(
        range(256), (0, 1, 2, 3, 255), environments
    ):
        case = pad, player_state, engine, area, page, y
        observed = pad_call(cpu, *case)
        expected = pad_expected(*case)
        if observed != expected:
            raise ValueError(f"pad case {case}: ROM {observed}, expected {expected}")
        pad_count += 1
    direction_count = 0
    for speed, previous in product(range(256), repeat=2):
        observed = direction_call(cpu, speed, previous)
        expected = direction_expected(speed, previous)
        if observed != expected:
            raise ValueError(f"direction {(speed, previous)}: ROM {observed}, expected {expected}")
        direction_count += 1
    controls = check_controls(cpu)
    print(f"{rom}: {pad_count} pad cases, {direction_count} direction cases matched; "
          f"{controls} mutations detected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    try:
        check(args.rom)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
