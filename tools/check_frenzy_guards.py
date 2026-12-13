# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the World NTSC frenzy timer guards from two ROM entry points.

Test the ordinary initialiser and direct frenzy dispatch, even for ID 19
which ordinarily returns before frenzy dispatch. Neither the setup nor the
choice of slot and ID is claimed reachable. Monitor actual writes so a
same-value reload would also fail the nonzero-timer check.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from check_enemy_records import FLAG, FRENZY, ID, RETURN, verify
from prove_accel import PRG_DIGEST
from replay import read_rom


TIMER, INITIALISE, DISPATCH = 0x78F, 0xC26C, 0xC7A0
# ID maps to handler, store and expected reload with zero random bytes,
# delay index zero, castle area type, no Bowser and normal difficulty.
HANDLERS = {
    18: (0xC3A4, 0xC3AF, 128),
    19: (0xC7B7, None, None),
    20: (0xC4A8, 0xC4B9, 16),
    21: (0xC5A3, 0xC5C9, 223),
    22: (0xC63D, 0xC644, 32),
    23: (0xC69C, 0xC6F7, 32),
}
WATCH = {DISPATCH, 0xC2F0}
for handler, store, _ in HANDLERS.values():
    WATCH.add(handler)
    if store is not None:
        WATCH.add(store)


class Memory(list):
    def __init__(self):
        super().__init__([0]*65536)
        self.writes = []

    def __setitem__(self, address, value):
        if isinstance(address, int) and address < 0x2000 and address % 2048 == TIMER:
            self.writes.append((address, value))
        super().__setitem__(address, value)


def trial(cpu, entry, enemy, slot, timer):
    m = cpu.memory
    m[:2048] = [0]*2048
    m[8], m[ID+slot], m[TIMER] = slot, enemy, timer
    m[0x74E], m[0x75F] = 3, 7
    if enemy == 22:
        # Fireworks look for a star flag and decrement the remaining count.
        other = (slot+1) % 6
        m[FLAG+other], m[ID+other], m[0x6D7] = 1, 49, 1
    m.writes.clear()
    cpu.pc, cpu.x, cpu.a, cpu.y = entry, slot, 0, 0
    cpu.sp, cpu.p = 0xFD, cpu.UNUSED
    cpu.stPushWord(RETURN-1)
    trace = []
    label = (hex(entry), enemy, slot, timer)
    for _ in range(512):
        if cpu.pc == RETURN:
            break
        if cpu.pc in WATCH:
            trace.append(cpu.pc)
        cpu.step()
    else:
        raise ValueError(("no return", label, hex(cpu.pc)))

    handler, store, value = HANDLERS[enemy]
    bypass = entry == INITIALISE and enemy == 19
    expected = [0xC2F0] if bypass else [DISPATCH, handler]
    writes = []
    if timer == 0 and store is not None and (enemy, slot) != (18, 5):
        expected.append(store)
        writes.append((TIMER, value))
    verify(label, (trace, m.writes), (expected, writes))
    verify(label, (m[FRENZY], m[TIMER], cpu.sp),
           (0 if bypass else enemy, value if writes else timer, 0xFD))
    return bool(writes)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC")
    cpu = MPU(memory=Memory())
    cpu.memory[0x8000:] = prg
    for entry in (INITIALISE, DISPATCH):
        reloads = calls = 0
        for enemy, slot in product(HANDLERS, range(6)):
            reloads += trial(cpu, entry, enemy, slot, 0)
            for timer in range(1, 256):
                trial(cpu, entry, enemy, slot, timer)
                calls += 1
        print(hex(entry), calls, "nonzero timers without writes,", reloads, "of 36 zero timers reloaded")


if __name__ == "__main__":
    main()
