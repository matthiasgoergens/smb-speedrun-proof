# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Link the NTSC right-wall correction directly to a horizontal move.

Preserve speed, force, mask and X between calls. The synthetic controls
restore only Right. Input and land friction tables are preset, so this
tests both horizontal paths after table selection and animation. No
intervening game services or controller reachability are modelled.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_friction import CONSTANTS, seed_physics
from check_impede import COLLISION, ENTRY, FORCE, FRACTION, PAGE, PIXEL, SPEED, TIMER
from prove_accel import PRG_DIGEST
from replay import read_rom


def run(cpu, entry, stop):
    cpu.pc = entry
    for _ in range(128):
        cpu.step()
        if cpu.pc == stop and cpu.sp == 0xfd:
            return
    raise ValueError(("missed return", hex(entry), hex(stop), hex(cpu.pc), cpu.sp))


def position(m):
    return (m[PAGE] << 16) + (m[PIXEL] << 8) + m[FRACTION]


def observe(cpu, table, force, pad, air, initial_mask, restore):
    m = cpu.memory
    m[0x450], m[0x456], adder = table
    m[0x701], m[0x702] = divmod(adder, 256)
    m[0x0c], m[0x33], m[0x70e] = pad, 2, 0
    m[PAGE], m[PIXEL], m[FRACTION] = 2, 0, force
    m[0], m[SPEED], m[FORCE], m[COLLISION], m[TIMER] = 1, 40, force, initial_mask, 0
    cpu.sp, cpu.p = 0xfd, cpu.UNUSED
    cpu.stPushWord(0x7fff)
    run(cpu, ENTRY, 0x8000)
    start = position(m)
    wall = start, m[SPEED], m[FORCE], m[COLLISION], m[TIMER]
    if wall != (511*256+force, 0, force, initial_mask & 0xfe, 16):
        raise ValueError(("wall correction", wall))
    if restore:
        m[COLLISION] |= 1
    if air:
        run(cpu, 0xb3ac, 0xb3b6)
    else:
        run(cpu, 0xb35d, 0xb369)
    speed = (m[SPEED]+128) % 256 - 128
    return m[COLLISION], speed, m[FORCE], position(m)-start, m[0x33]


def expected(table, force, pad, air, initial_mask, restore):
    mask = (initial_mask & 0xfe) | restore
    buttons = pad & mask
    # From byte zero even the doubled run adder stays below both caps.
    delta = table[2] if buttons & 1 else -table[2] if buttons else 0
    speed, after = divmod(force+delta, 256)
    return mask, speed, after, 16*speed, pad if pad and not air else 2


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    constants = cpu.memory[CONSTANTS:CONSTANTS+10]
    tables = sorted({seed_physics(constants, False, mode, fast, intro, turn, 0)
                     for mode, fast, intro, turn in product(range(2), repeat=4)})
    if len(tables) != 12:
        raise ValueError(("land tables", tables))

    counts = Counter()
    print("left right adder force pad air initial_mask restore mask speed next_force dx face")
    for case in product(tables, range(256), range(4), (0, 1), (0xfd, 0xff), (0, 1)):
        observed = observe(cpu, *case)
        print(*case[0], *case[1:], *observed)
        if observed != expected(*case):
            raise ValueError((case, observed, expected(*case)))
        table, force, pad, air, _, restore = case
        positive = observed[1] > 0
        if positive != bool(restore and pad & 1 and force+table[2] >= 256):
            raise ValueError(("Right control", case, observed))
        counts[air, restore, positive] += 1
    print(sum(counts.values()), dict(counts), file=sys.stderr)


if __name__ == "__main__":
    main()
