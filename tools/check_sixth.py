# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Probe an empty sixth slot on the World NTSC 8-4 final approach.

Enter the dispatcher with no loop or queue pending, area task zero and
the normal page latch. Test individual calls, including synthetic combinations
of cursor and camera position. Other slots, power-ups, level scripts and
intervening writes are outside this check.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from check_castle_latch import LAND, setup
from check_enemy_records import (
    FALLBACK, FLAG, FRENZY, ID, OFFSET, PAGE_SELECT, PARSE, QUEUE,
    QUEUE_WRITE, RETURN, VINE_FLAG, run, verify,
)
from prove_accel import PRG_DIGEST
from replay import read_rom


DISPATCH, REJECT, TRANSFER, QUEUED = 0xC047, 0xC163, 0xC231, 0xC134
TIMER = 0x78F
SLOT = 5
# Page and latch on entry to each record, including retries of cursor 51.
RECORDS = ((42, 14, 0), (44, 16, 1), (47, 16, 0), (49, 17, 0),
           (51, 17, 0), (51, 18, 1), (53, 18, 0))


def prepare(cpu, record, edge):
    setup(cpu, LAND, *record)
    m = cpu.memory
    m[0x74E] = 3
    m[0x71A], m[0x71C] = divmod(edge, 256)
    m[0x71B], m[0x71D] = divmod(edge+255, 256)
    m[8] = SLOT
    return m


def invoke(cpu):
    cpu.pc, cpu.x, cpu.a, cpu.y = DISPATCH, SLOT, 0, 0
    cpu.sp, cpu.p = 0xFD, cpu.UNUSED
    cpu.stPushWord(RETURN-1)
    trace = []
    for _ in range(512):
        if cpu.pc == RETURN:
            verify("RTS", (cpu.sp, cpu.x), (0xFD, SLOT))
            return trace
        if cpu.pc in (PARSE, REJECT, TRANSFER, FALLBACK, QUEUED):
            trace.append(cpu.pc)
        cpu.step()
    raise ValueError(("missing return", hex(cpu.pc)))


def probe(cpu, record, edge, fallback, timer):
    m = prepare(cpu, record, edge)
    m[FRENZY], m[VINE_FLAG] = fallback
    m[TIMER] = timer
    label = (record, edge, fallback, timer)
    transfer = record[0] == 44
    verify(label, invoke(cpu), [PARSE, TRANSFER if transfer else REJECT])
    verify(label, m[OFFSET:PAGE_SELECT+1], [47, 16, 0] if transfer else list(record))
    verify(label, m[0x750:0x752], [229, 1] if transfer else [255, 255])
    verify(label, (m[FLAG+SLOT], m[ID+SLOT], m[TIMER]), (0, 0, timer))


def controls(cpu):
    # The terminator bypasses the guard. Losing the latch at 44 also puts
    # the transfer one page farther away, exposing the same fallback.
    for record in ((57, 19, 0), (44, 16, 0)):
        for timer in (0, 1):
            m = prepare(cpu, record, 4096)
            m[FRENZY], m[TIMER] = 21, timer
            verify(record, invoke(cpu), [PARSE, FALLBACK])
            verify(record, (m[FLAG+SLOT], m[ID+SLOT], m[TIMER], m[OFFSET]),
                   (int(timer == 0), 21, timer or 223, record[0]))
    # Exercise actual queue-table entries with no duplicate in slots 0–4.
    for index, value, flag, enemy in ((8, 20, 1, 20), (9, 23, 1, 8), (10, 24, 0, 24)):
        m = prepare(cpu, (53, 18, 0), 4416)
        m[0] = index
        run(cpu, QUEUE_WRITE, {RETURN})
        verify(index, m[QUEUE], value)
        verify(index, invoke(cpu), [QUEUED])
        verify(index, (m[QUEUE], m[FLAG+SLOT], m[ID+SLOT], m[OFFSET]), (0, flag, enemy, 53))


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
    for case in product(RECORDS, range(4096, 4418), ((0, 0), (21, 0), (0, 1)), (0, 1, 255)):
        probe(cpu, *case)
        count += 1
    print(count, "empty slot 5 calls, cursor 44 transfers and all other records reject")
    print("terminator, cleared latch and three queue controls passed")


if __name__ == "__main__":
    main()
