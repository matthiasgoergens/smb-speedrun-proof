# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise fresh and cached vertical pipes on the NTSC World cartridge.

Cross every free timer byte with all four dry pipe records, all three
object slots and all 64 enemy masks. Each fresh call is followed by a
cached call at the next column. Pair representative calls with World
1-1 and a synthetic cached timer of one. Fail on any unexpected plant
allocation, cursor, cache or timer change. These are CPU fixtures.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


PIPES = {64: (195, 9), 68: (204, 6), 70: (212, 5), 80: (228, 6)}


def draw(cpu, slot, offset, column, fresh):
    m = cpu.memory
    cpu.pc, cpu.sp, cpu.p = 0x9595, 0xfd, cpu.UNUSED
    cpu.stPushWord(0x9570)  # Return directly to the caller's LDX $08.
    cpu.x = m[8] = slot
    cpu.y = m[0x72c]
    m[0x725], m[0x726] = divmod(column, 16)
    m[0x6a1:0x6ae] = [0]*13
    timer = m[0x730+slot]
    live = m[15:21]
    types = m[22:28]
    vacancy = next((i for i in range(5) if not live[i]), None)
    expected = vacancy if timer and m[0x75f] else None
    writes = []
    for _ in range(512):
        if cpu.pc == 0x957b:
            break
        if cpu.pc == 0x9917:
            writes.append(cpu.x)
        cpu.step()
    else:
        raise ValueError(("timeout", hex(cpu.pc)))
    if expected is not None:
        live[expected], types[expected] = 1, 13
        x = m[0x6e+expected]*256 + m[0x87+expected]
        y = m[0xcf+expected]
        if (x, y, m[0xb6+expected]) != (column*16+8, PIPES[offset][1]*16+32, 1):
            raise ValueError(("position", expected, x, y))
    if (writes != ([] if expected is None else [expected])
            or m[15:21] != live or m[22:28] != types):
        raise ValueError(("allocation", expected, writes, m[15:21], m[22:28]))
    observed = (m[0x72c], m[0x72b], m[0x72d+slot], m[0x730+slot], cpu.x, cpu.sp)
    want = (offset+2, 0, offset, 0 if fresh else (timer-1) % 256, slot, 0xfd)
    if observed != want:
        raise ValueError(("object", observed, want))
    return expected


def trial(cpu, offset, slot, mask, timer, world, repeat):
    m = cpu.memory
    column, _ = PIPES[offset]
    m[:2048] = [0]*2048
    m[0xe7], m[0xe8] = 0xfc, 0xa3
    m[0x75f] = world-1
    m[0x72a], m[0x72b], m[0x72c] = column//16, 1, offset
    m[0x72d+slot], m[0x730+slot] = 255, timer
    m[15:21] = [(mask >> i) & 1 for i in range(6)]
    first = draw(cpu, slot, offset, column, True)
    if repeat:
        m[0x730+slot] = 1
    second = draw(cpu, slot, offset, column+1, False)
    return first, second


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    for offset, (column, _) in PIPES.items():
        for label, world, repeat, timers in (
                ("ordinary", 8, False, range(128, 256)),
                ("cached-one", 8, True, (255,)),
                ("world-1-1", 1, False, (255,))):
            counts = Counter()
            for slot, mask, timer in product(range(3), range(64), timers):
                try:
                    first, second = trial(cpu, offset, slot, mask, timer, world, repeat)
                except ValueError as err:
                    raise ValueError((offset, slot, mask, timer, label)) from err
                counts[first is not None, second is not None] += 1
            print(offset, column, label, "pairs", sum(counts.values()), counts)


if __name__ == "__main__":
    main()
