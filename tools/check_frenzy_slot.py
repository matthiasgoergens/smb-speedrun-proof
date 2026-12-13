# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check whether the 8-4 flame frenzy can occupy slot 1 before Bowser.

Isolate slots 0 and 1, with normal timer service, no player contact, no
pending loop or queue and area task zero. All other slots remain empty
until Bowser allocates his rear. Initial timer values are synthetic.
"""

import argparse
import hashlib
from pathlib import Path

from py65.devices.mpu6502 import MPU

from check_castle_latch import LAND, setup
from check_enemy_records import FALLBACK, FLAG, FRENZY, ID, OFFSET, PARSE, RETURN, verify
from check_flame import CULL, DISPATCH, ERASE, HARD, INIT, TIMER
from prove_accel import PRG_DIGEST
from replay import read_rom


TICK, STOP, BOWSER = 0x80F0, 0x811B, 0xC549


def run(cpu, pc, slot, edge):
    m = cpu.memory
    m[0x71A], m[0x71C] = divmod(edge, 256)
    m[0x71B], m[0x71D] = divmod(edge+255, 256)
    m[8] = cpu.x = slot
    cpu.a = cpu.y = 0
    cpu.pc, cpu.sp, cpu.p = pc, 0xFD, cpu.UNUSED
    if pc != TICK:
        cpu.stPushWord(RETURN-1)
    trace = []
    for _ in range(1024):
        if cpu.pc == (STOP if pc == TICK else RETURN):
            verify("stack", cpu.sp, 0xFD)
            return trace
        if cpu.pc in (PARSE, FALLBACK, INIT, BOWSER):
            trace.append(cpu.pc)
        cpu.step()
    raise ValueError(("runaway", pc, slot, edge, hex(cpu.pc)))


def start(cpu, timer):
    setup(cpu, LAND, 51, 18, 1)
    m = cpu.memory
    m[TIMER] = timer
    verify("slot 0 path", run(cpu, DISPATCH, 0, 4385), [PARSE, INIT])
    verify("slot 0", (m[FLAG:FLAG+2], m[ID], m[OFFSET], m[FRENZY], m[TIMER]),
           ([1, 0], 21, 53, 21, timer or 223))


def probe(cpu, edge, timer):
    # Keep the flame delay table index at zero by bypassing slot 0's reload.
    start(cpu, timer or 1)
    m = cpu.memory
    # Isolate the timer at slot 1 entry, including zero after a fresh spawn.
    m[TIMER] = timer
    trace = run(cpu, DISPATCH, 1, edge)
    label = (edge, timer)
    if edge == 4416:
        verify(label, trace, [PARSE, FALLBACK, INIT])
        verify(label, (m[FLAG+1], m[ID+1], m[OFFSET], m[TIMER]),
               (int(timer == 0), 21, 53, timer or 223))
    else:
        verify(label, trace, [PARSE, BOWSER])
        verify(label, (m[FLAG+1], m[ID+1], m[OFFSET], m[TIMER]), (1, 45, 55, timer))


def sequence(cpu, timer):
    start(cpu, timer)
    m = cpu.memory
    activation = None
    for tick in range(14):
        edge = 4385 + (5*tick)//2
        label = (timer, tick, edge)
        if tick:
            before = m[TIMER]
            run(cpu, TICK, 0, edge)
            verify(label, (m[9], m[TIMER]), (tick, max(0, before-1)))
            run(cpu, DISPATCH, 0, edge)
        trace = run(cpu, DISPATCH, 1, edge)
        verify(label, (m[FLAG], m[ID], m[FRENZY]), (1, 21, 21))
        if activation is not None:
            verify(label, trace, [])
        elif tick < 13:
            verify(label, trace, [PARSE, FALLBACK, INIT])
        else:
            verify(label, trace, [PARSE, BOWSER])
        if activation is None and m[FLAG+1]:
            activation = (tick, m[ID+1])
        flame = 1 <= timer <= min(tick, 12)
        bowser = tick == 13 and not flame
        verify(label, (m[FLAG+1], m[ID+1], m[OFFSET]),
               (int(flame or bowser), 45 if bowser else 21, 55 if bowser else 53))
    return activation


def plants(cpu):
    for slot, x in enumerate((4152, 4264)):
        for edge in (x+16, x+17, 4287, 4288):
            setup(cpu, LAND)
            m = cpu.memory
            m[FLAG+slot], m[ID+slot] = 1, 13
            m[0x6E+slot], m[0x87+slot] = divmod(x, 256)
            run(cpu, CULL, slot, edge)
            verify(("plant", slot, edge), (m[FLAG+slot], m[ID+slot]),
                   (1, 13) if edge == x+16 else (0, 0))


def reloads(cpu):
    for k in range(8):
        for hard in (0, 1):
            setup(cpu, LAND, 51, 18, 1)
            m = cpu.memory
            m[0x367], m[HARD] = k, hard
            verify("reload path", run(cpu, DISPATCH, 0, 4385), [PARSE, INIT])
            delay = (96 if k in (1, 5, 6) else 223) - 16*hard
            verify(("reload", k, hard), (m[TIMER], m[FRENZY], m[0x367]),
                   (delay, 21, (k+1) % 8))
    # Point the owner index at an existing Bowser in slot 2.
    setup(cpu, LAND, 51, 18, 1)
    m[0x368], m[FLAG+2], m[ID+2] = 2, 1, 45
    m[0x6E+2], m[0x87+2], m[0xCF+2] = 18, 112, 128
    verify("other path", run(cpu, DISPATCH, 0, 4385), [PARSE, INIT])
    verify("existing Bowser", (m[TIMER], m[FRENZY], m[0x87], m[0xCF]), (0, 0, 98, 136))


def alias(cpu):
    # Force an erase after loading the first delay. Only slot 5 shares
    # the frenzy timer. A second flame can then occupy slot 1.
    for slot in range(6):
        start(cpu, 0)
        m = cpu.memory
        m[FLAG+slot], m[ID+slot] = 1, 46
        run(cpu, ERASE, slot, 4385)
        verify(("erase", slot), (m[TIMER], m[FLAG+slot]), (0 if slot == 5 else 223, 0))
        verify(("fallback", slot), run(cpu, DISPATCH, 1, 4385), [PARSE, FALLBACK, INIT])
        verify(("second flame", slot), (m[FLAG+1], m[ID+1]), (int(slot == 5), 21))
    start(cpu, 0)
    m[TIMER] = 0
    verify("slot 5 guard", run(cpu, DISPATCH, 5, 4416), [PARSE])
    verify("slot 5 inactive", (m[FLAG+5], m[TIMER], m[OFFSET]), (0, 0, 53))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    alias(cpu)
    print("only erasing slot 5 clears the delay, empty slot 5 stalls at record 53")
    plants(cpu)
    reloads(cpu)
    print("8 plant checks, 16 delay loads and the existing Bowser control passed")
    for timer in range(256):
        for edge in (4416, 4417):
            probe(cpu, edge, timer)
    print("512 probes, at 4416 only timer zero activates slot 1, at 4417 Bowser wins")
    for timer in range(256):
        observed = sequence(cpu, timer)
        verify(("first activation", timer), observed,
               (timer, 21) if 1 <= timer <= 12 else (13, 45))
    print("256 sequences, initial timers 1–12 give slot 1 to a second flame at expiry")


if __name__ == "__main__":
    main()
