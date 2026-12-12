# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the World NTSC 8-4 flame in slot zero over 13 isolated updates.

Start at cursor 51 with page 18 already latched, slot zero free, no Bowser,
no player contact and no intervening writes by other slots. Apart from the
specified fields RAM starts clear. Model neither the timer service nor the
rest of the frame. Artificial camera jumps test both removal boundaries.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from check_castle_latch import LAND, setup
from check_enemy_records import FLAG, FRENZY, ID, OFFSET, PAGE_SELECT, PARSE, RETURN, verify
from prove_accel import PRG_DIGEST
from replay import read_rom


DISPATCH, INIT, MOVE, CULL, ERASE = 0xC047, 0xC5A3, 0xD1EB, 0xD67A, 0xC998
TIMER, RANDOM, HARD, FREEZE, FRACTION = 0x78F, 0x7A7, 0x6CC, 0x747, 0x401


def invoke(cpu, pc, edge):
    m = cpu.memory
    m[0x71A], m[0x71C] = divmod(edge, 256)
    m[0x71B], m[0x71D] = divmod(edge+255, 256)
    m[8] = cpu.x = cpu.y = cpu.a = 0
    cpu.pc, cpu.sp, cpu.p = pc, 0xFD, cpu.UNUSED
    cpu.stPushWord(RETURN-1)
    trace = []
    for _ in range(1024):
        if cpu.pc == RETURN:
            verify("return", (cpu.sp, cpu.x), (0xFD, 0))
            return trace
        if cpu.pc in (INIT, MOVE, CULL, ERASE):
            trace.append(cpu.pc)
        cpu.step()
    raise ValueError(("did not return", hex(cpu.pc), edge))


def check(m, label, x, y):
    verify(label, (m[FLAG], m[ID], m[FRENZY], m[OFFSET:PAGE_SELECT+1]),
           (1, 21, 21, [53, 18, 0]))
    verify(label, ((256*m[0x6E]+m[0x87])*256+m[FRACTION], m[0xB6], m[0xCF]),
           (x, 1, y))


def spawn(cpu, edge, random, hard, timer):
    setup(cpu, LAND, 51, 18, 1)
    m = cpu.memory
    m[RANDOM], m[HARD], m[TIMER] = random, hard, timer
    m[FRACTION] = 255
    label = (edge, random, hard, timer)
    verify(label, invoke(cpu, PARSE, edge), [INIT])
    if timer:
        # $C5A6 returns early, retaining the record coordinates and old fraction.
        x, y = 4688*256+255, 176
        verify(label, m[TIMER], timer)
    else:
        x, y = (edge+287)*256, (144, 128, 112, 144)[random & 3]
        verify(label, (m[TIMER], m[0x417]), (223-16*hard, random & 3))
    check(m, label, x, y)
    return x, y


def trial(cpu, edge, random, hard, timer, frozen, rate):
    x, y = spawn(cpu, edge, random, hard, timer)
    m = cpu.memory
    m[FREEZE] = frozen
    for tick in range(1, 14):
        m[9] = tick
        camera = edge + (rate*tick+1)//2
        label = (edge, random, hard, timer, frozen, rate, tick)
        verify(label, invoke(cpu, DISPATCH, camera), [MOVE, CULL])
        if not frozen:
            x -= 320+32*hard
        check(m, label, x, y)


def controls(cpu):
    setup(cpu, LAND, 51, 18, 1)
    verify("one pixel early", invoke(cpu, PARSE, 4384), [])
    verify("stall", (cpu.memory[FLAG], cpu.memory[OFFSET]), (0, 51))
    for distance in (-73, -72, 327, 328):
        x, _ = spawn(cpu, 4385, 0, 0, 0)
        cpu.memory[FREEZE] = 1
        erased = distance in (-73, 328)
        trace = invoke(cpu, DISPATCH, x//256-distance)
        verify(distance, trace, [MOVE, CULL, ERASE] if erased else [MOVE, CULL])
        verify(distance, (cpu.memory[FLAG], cpu.memory[ID]), (0, 0) if erased else (1, 21))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    controls(cpu)
    count = 0
    # Camera rates in half-pixels per update. Include a faster stress case.
    for case in product((4385, 4386, 4387, 4388), (0, 1, 2, 255), (0, 1), (0, 1), (0, 1), (0, 5, 6)):
        trial(cpu, *case)
        count += 1
    print(count, "flames retained for 13 updates each, stall and four culling controls passed")


if __name__ == "__main__":
    main()
