# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise World NTSC 8-4 Bowser allocation from cursor 53.

Direct calls test each free X independently. The six-slot pass uses synthetic
self-referencing flags to keep occupied slots busy without running their AI.
Loop, queue, frenzy and floating scores are clear. No reachability is assumed.
Cycle counts cover only the isolated py65 parser call, excluding the JSR.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from check_castle_latch import LAND, PAGE_SELECT, setup
from check_enemy_records import FLAG, ID, OFFSET, PARSE, RETURN, verify
from prove_accel import PRG_DIGEST
from replay import read_rom


FRONT, REAR = 0x368, 0x6CF
LOOP, DONE = 0xAF01, 0xAF10
INIT, DUPLICATE = 0xC549, 0xC575
SLOTS = range(6)


def prepare(cpu, mask, edge):
    setup(cpu, LAND, 53, 18)
    m = cpu.memory
    m[0x71B], m[0x71D] = divmod(edge + 255, 256)
    m[FRONT] = m[REAR] = m[0x363] = m[0x369] = 255
    for i in SLOTS:
        m[FLAG+i] = 128+i if mask & (1 << i) else 0
        m[0x1E+i] = 255
    cpu.sp, cpu.p = 0xFD, cpu.UNUSED
    cpu.x = cpu.y = cpu.a = 0
    return [i for i in SLOTS if not m[FLAG+i]]


def execute(cpu, start, stop):
    cpu.pc = start
    ticks = cpu.processorCycles
    trace = []
    for _ in range(1024):
        if cpu.pc == stop:
            verify("returned stack", cpu.sp, 0xFD)
            return trace, cpu.processorCycles - ticks
        if cpu.pc in (PARSE, INIT, DUPLICATE):
            trace.append((cpu.pc, cpu.x, cpu.memory[OFFSET]))
        cpu.step()
    raise ValueError(("did not return", hex(cpu.pc)))


def check_ram(m, label, mask, front, rear, cursor):
    verify(label, (m[FRONT], m[REAR], m[OFFSET]), (front, rear, cursor))
    flags = [128+i if mask & (1 << i) else 0 for i in SLOTS] + [0]
    if front != 255:
        flags[front], flags[rear] = 1, 128+front
        verify(label, (m[ID+front], m[0x1E+front]), (45, 0))
        verify(label, m[0x363:0x367], [0, 32, 2, 112])
        verify(label, (m[0x369], m[0x790], m[0x46+front], m[0x78A+front], m[0x483]),
               (0, 223, 223, 32, 5))
        for i in (front, rear):
            verify(label, (m[0x6E+i]*256 + m[0x87+i], m[0xB6+i], m[0xCF+i]),
                   (4720, 1, 128))
    verify(label, m[FLAG:FLAG+7], flags)


def direct(cpu, mask, edge, slot):
    free = prepare(cpu, mask, edge)
    m = cpu.memory
    m[8] = cpu.x = slot
    cpu.stPushWord(RETURN-1)
    trace, cycles = execute(cpu, PARSE, RETURN)
    label = ("parser", mask, edge, slot)
    front = rear = 255
    expected = [(PARSE, slot, 53)]
    if slot == 5:
        cursor, cost = 53, 43
    elif edge < 4417:
        cursor, cost = 53, 150
    elif edge > 4465:
        cursor, cost = 55, 167
    else:
        free.remove(slot)
        front, rear = slot, free[0] if free else 6
        cursor, cost = 55, 443 + 9*rear
        expected.extend([(INIT, slot, 53), (DUPLICATE, slot, 53)])
    verify(label, (trace, cycles, cpu.x, m[PAGE_SELECT]), (expected, cost, slot, 0))
    check_ram(m, label, mask, front, rear, cursor)


def dispatch(cpu, mask, edge, task):
    free = prepare(cpu, mask, edge)
    m = cpu.memory
    m[0x71F] = task
    trace, _ = execute(cpu, LOOP, DONE)
    label = ("dispatcher", mask, edge, task)
    front = rear = 255
    cursor = 53
    expected = []
    for slot in free:
        if task % 8 == 7 or slot == rear:
            continue
        expected.append((PARSE, slot, cursor))
        if slot < 5 and cursor == 53 and edge >= 4417:
            cursor = 55
            if edge <= 4465:
                # The scan can escape the array. The fixture leaves $15 zero.
                front, rear = slot, free[1] if len(free) > 1 else 6
                expected.extend([(INIT, slot, 53), (DUPLICATE, slot, 53)])
    verify(label, trace, expected)
    check_ram(m, label, mask, front, rear, cursor)
    escaped = rear == 6
    verify(label, escaped, len(free) == 1 and front < 5)
    return escaped


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    calls = passes = escapes = 0
    for mask, edge, slot in product(range(64), range(4416, 4467), SLOTS):
        if not mask & (1 << slot):
            direct(cpu, mask, edge, slot)
            calls += 1
    for mask, edge, task in product(range(64), (4416, 4417, 4465, 4466), range(16)):
        escapes += dispatch(cpu, mask, edge, task)
        passes += 1
    print(calls, "parser calls, camera 4417–4465 inclusive, 443 + 9*rear cycles on spawn")
    print(passes, "six-slot passes,", escapes, "synthetic rear writes beyond slot 5")


if __name__ == "__main__":
    main()
