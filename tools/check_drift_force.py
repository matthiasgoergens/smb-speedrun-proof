# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise two tick-213 releases on isolated NTSC horizontal calls.

Prescribe the initial state, wall contacts and landing timing. No claim
about vertical motion, camera code or reachability of these contacts.
"""

import argparse
import hashlib
from pathlib import Path

from py65.devices.mpu6502 import MPU

from check_raised_turns import run_to
from prove_accel import PRG_DIGEST
from replay import read_rom


def call(cpu, address):
    cpu.pc = address
    cpu.stPushWord(0x7fff)
    run_to(cpu, 0x8000)
    if cpu.sp != 0xfd:
        raise ValueError(("stack", address, cpu.sp))


def trial(prg, force, interrupt, ground, turn=False, facing=2, shift=0):
    cpu = MPU()
    cpu.sp = 0xfd
    cpu.p = cpu.UNUSED
    m = cpu.memory
    m[0x8000:] = prg
    m[0x74e], m[14], m[0x1d] = 3, 8, 1
    m[0x33], m[0x45], m[0x703] = facing, 1, 40
    m[0x57], m[0x700], m[0x705] = 40, 40, force
    # 640 * 199 - 8176, the earliest opening bound at impact.
    m[0x6d], m[0x86], m[0x400] = 1, 209, 128
    if turn:
        # Move impact one tick later. Begin at loss 8336, then
        # prescribe eight pushes, from 205 through 212 inclusive.
        m[0x6d], m[0x86], m[0x400] = (119664+shift).to_bytes(3, 'big')
    impact = 201 if turn else 200
    last_idle = 205 if turn else 204
    crossing = 0
    for tick in range(impact, 238):
        # A masked Right on the last drift update refreshes magnitude
        # without changing velocity. It is the negative control.
        m[12] = int(tick > 213 or (tick == 213 and interrupt))
        m[0x490] = 0 if tick == 213 and interrupt else 3
        land = ground != 0 and tick == 213+ground
        if turn and tick == 229:
            land = True
            m[12], m[0x490] = 2, 3
        m[0x1d] = int(not land)
        m[0x0a] = 65 if land and m[12] == 1 else m[12]
        m[0x6fc] = m[0x0a]
        # Also exercise the opening call assumption of leftward
        # movement direction at release, with facing 3 for a mismatch.
        if facing == 3:
            m[0x45] = 2 if tick == 214 else 1
        before = m[0x57]
        call(cpu, 0xb51c)
        if land:
            call(cpu, 0xb58f)
        cpu.pc, stop = (0xb35d, 0xb366) if land else (0xb3ac, 0xb3b3)
        run_to(cpu, stop)
        call(cpu, 0xbf09)
        side = 1 if tick == impact else 2 if last_idle < tick <= 213 else 0
        if side:
            m[0] = side
            call(cpu, 0xdf4b)
        x = 65536*m[0x6d] + 256*m[0x86] + m[0x400]
        v = 256*((m[0x57]+128) % 256-128) + m[0x705]
        print(f"shift-{shift}" if shift else "turn" if turn else "base", facing, force, int(interrupt), ground, tick, side, x, v,
              m[0x700], m[0x703], m[0x33])
        if tick > 213 and before < 25 and v >= 6400:
            if not land or m[0x33] != 1:
                raise ValueError(("unexpected crossing", tick, force, interrupt, ground))
            crossing = tick-213
        if tick <= 213:
            expected = 0 if interrupt and tick == 213 else 40
            if (v, m[0x700], x) != (force, expected, (120048+shift if turn else 119552)+256*max(0, tick-last_idle)):
                raise ValueError(("drift", force, interrupt, tick, v, m[0x700], x))
        if tick == 214:
            if v != force + (416 if interrupt else 456):
                raise ValueError(("release", force, interrupt, v))
        if tick == 228:
            lead = x//256-((120048+shift)//256 if turn else 467)
        if tick == 234:
            loss21 = 640*234-x
    loss24 = 640*237-x
    release_loss = 14224-shift if turn else 14464
    if loss24 < release_loss + 7520:
        raise ValueError(("recovery tail", force, ground, interrupt, turn, loss24))
    return lead, loss21, crossing, loss24


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    for force in range(256):
        for interrupt in (False, True):
            for ground in (0, 15, 16, 17):
                lead, loss, crossing, loss24 = trial(prg, force, interrupt, ground)
                print("result", force, int(interrupt), ground, lead, loss, crossing, loss24)
                if loss < 14464 + 7216 or (not crossing and loss < 14464 + 7536):
                    raise ValueError(("deadline", force, interrupt, ground, loss))
                if force == 255 and not interrupt and ground == 15 and crossing != 15:
                    raise ValueError("missing positive control")

    for facing in (2, 3):
        for force in range(256):
            lead, loss, crossing, loss24 = trial(prg, force, False, 15, turn=True, facing=facing)
            print("turn-result", facing, force, lead, loss, crossing, loss24)
            if (lead >= 21 and loss <= 21616) != (force >= 248):
                raise ValueError(("turn threshold", facing, force, lead, loss))


    # Shift the impact from 468+240/256 to 469+fraction/256.
    # Check the approach budget separately from the recovery deadline.
    for fraction in (112, 128, 144, 160):
        shift = fraction+16
        for force in range(256):
            lead, _, crossing, loss = trial(prg, force, False, 15, turn=True, shift=shift)
            approach = 8336-shift
            passes = approach >= 8176 and lead >= 21 and loss <= 21600
            print("phase-result", fraction, force, approach, lead, crossing, loss, int(passes))
            if passes != (128 <= fraction <= 144 and force >= 248):
                raise ValueError(("phase", fraction, force, approach, lead, loss))


if __name__ == "__main__":
    main()
