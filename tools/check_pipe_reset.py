# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare NTSC area initialisation and page-16 rewind on pipe caches.

Use the same three distinct timer bytes for both paths, rotating every
byte through each slot with pipe and non-pipe offsets. Check all slots
after each routine. Pair injected busy timers 0 and 1 at every pipe
and object slot, then dispatch the cached record after rewind. A single
wrong byte or allocation fails the test. This does not establish that
the injected records can survive in play.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


def run(cpu, pc, stop, limit):
    cpu.pc, cpu.p = pc, cpu.UNUSED
    for _ in range(limit):
        if cpu.pc == stop:
            return
        cpu.step()
    raise ValueError(("instruction limit", hex(pc), hex(cpu.pc)))


def fixture(cpu, cache, timers):
    m = cpu.memory
    m[:2048] = [0]*2048
    m[0x75f], m[0x74e], m[0x752], m[0x751] = 7, 3, 1, 12
    m[0xe7], m[0xe8] = 0xfc, 0xa3
    m[0x725], m[0x72a], m[0x72b], m[0x72c] = 16, 16, 1, 104
    m[0x6d], m[0x71a], m[0x71b] = 15, 14, 15
    m[0x72d:0x730], m[0x730:0x733] = cache, timers
    m[15:21] = [1]*6
    cpu.sp = 0xfd


def rewind(cpu):
    m = cpu.memory
    cpu.y = 10
    before = m[0x72d:0x733]
    for entry in (0xc08c, 0xd071):
        cpu.stPushWord(0x7fff)
        run(cpu, entry, 0x8000, 256)
        if (cpu.sp != 0xfd or m[0x725] != 12 or m[0x72a:0x72d] != [12, 0, 64]
                or m[0x72d:0x733] != before):
            raise ValueError(("rewind", hex(entry), before, m[0x72a:0x733]))
    if m[15:21] != [0, 0, 0, 0, 0, 1]:
        raise ValueError(("enemy clear", m[15:21]))


def check_resets(cpu):
    m = cpu.memory
    for cache, base in product(([64, 70, 80], [74, 78, 82]), range(256)):
        timers = [(base+i*85) % 256 for i in range(3)]
        fixture(cpu, cache, timers)
        run(cpu, 0x8fe4, 0x902a, 20000)
        if (cpu.sp != 0xfd or m[0x725] != 12 or
                m[0x72c:0x733] != [0, 0, 0, 0, 255, 255, 255]):
            raise ValueError(("area", cache, timers, m[0x72c:0x733]))
        fixture(cpu, cache, timers)
        rewind(cpu)
    print("paired resets", 512, "slot comparisons", 1536)


def check_cached(cpu):
    m = cpu.memory
    for slot, offset, timer in product(range(3), (64, 68, 70, 80), (0, 1)):
        cache, timers = [0]*3, [255]*3
        cache[slot], timers[slot] = offset, timer
        fixture(cpu, cache, timers)
        rewind(cpu)
        cpu.x = m[8] = slot
        cpu.y = m[0x72c]
        cpu.stPushWord(0x9570)
        run(cpu, 0x9595, 0x957b, 512)
        timers[slot] = (timer-1) % 256
        if (m[0x72c:0x733] != [64, *cache, *timers] or cpu.x != slot or cpu.sp != 0xfd
                or m[15:21] != [timer, 0, 0, 0, 0, 1] or m[22] != 13*timer):
            raise ValueError(("cached", slot, offset, timer, m[0x72c:0x733], m[15:23]))
        print("slot", slot, "offset", offset, "timer", timer,
              "after", m[0x730+slot], "spawn", m[15])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    check_resets(cpu)
    check_cached(cpu)


if __name__ == "__main__":
    main()
