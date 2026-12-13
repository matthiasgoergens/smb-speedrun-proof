# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Follow a small-player relaunch from inside the first NTSC 4-2 wall.

The fixture begins after the jump gate. Run the ROM jump initialisation,
air gravity selector, vertical movement and background routines. Carry
the resulting position and velocity through each collision. The input
to horizontal movement is held at zero speed with direction 2. The
intervening input, horizontal movement and timer services are omitted.
These are isolated routine traces, without a controller reachability claim.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_coast_side import snapshot
from prove_accel import PRG_DIGEST
from replay import read_rom


def call(cpu, pc, stop=0x8000):
    cpu.pc = pc
    if stop == 0x8000:
        cpu.stPushWord(0x7fff)
    for _ in range(1500):
        if cpu.pc == stop and cpu.sp == 0xfd:
            return
        cpu.step()
    raise ValueError((hex(pc), hex(stop), hex(cpu.pc), cpu.sp))


def trace(cpu, ram, base, saved, tile, timer):
    m = cpu.memory
    m[:2048] = ram
    head = 0x64e + base - 144
    m[head], m[0x784], m[0x67d] = tile, timer, 0
    m[0x1d], m[0x86], m[0xce], m[0x700] = 0, 472-256, base, saved
    m[0x45], m[0x57], m[0x785] = 2, 0, 0
    cpu.sp, cpu.x, cpu.p = 0xfd, 0, cpu.UNUSED
    call(cpu, 0xb4a0, 0xb51c)
    for tick in range(1, 11):
        if tick > 1:
            call(cpu, 0xb376, 0xb3ac)
        start = 256*m[0x6d] + m[0x86]
        before = (m[0x709], m[0x9f], m[0x433])
        call(cpu, 0xbf4d)
        moved = (m[0xce], m[0x416], m[0x9f], m[0x433])
        call(cpu, 0xdc64)
        yield (tick, start, *before, *moved, 256*m[0x6d]+m[0x86]-start,
               m[0xce], m[0x416], m[0x9f], m[0x433], m[0x1d], m[head],
               m[0x784], m[0x57], m[0x45])
        if m[0x1d] == 0:
            return
    raise ValueError("missed landing")


def predicted(base, saved, tile, timer):
    # These short traces terminate before the terminal speed clamp.
    jump, first, fall = ((4, 32, 112) if saved < 16 else
                         (4, 30, 96) if saved < 25 else (5, 40, 144))
    fresh = tile == 0x52 and timer == 0
    y, v = 256*base, -256*jump
    for tick in range(1, 11):
        g = first if tick == 1 else fall
        before = g, v//256 % 256, v % 256
        y, v = y+v, v+g
        moved = y//256, y % 256, v//256 % 256, v % 256
        if tick == 1:
            v = v % 256 + (0 if fresh else 256)
        land = y >= 256*base
        if land:
            y, v = 256*base + y % 256, 0
        yield (tick, 471+tick, *before, *moved, -1 if land else 1,
               y//256, y % 256, v//256, v % 256, int(not land),
               0x23 if fresh else tile, 16 if fresh else timer, 0, 2)
        if land:
            return
    raise ValueError("prediction missed landing")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    ram = snapshot(args.core, rom, args.maru)
    if (ram[0x64e:0x67f:16] != bytes([0x52]*4) or ram[0x754] != 1 or
            any(ram[i] for i in (0x704, 0x70e, 0x3ee, 0x747))):
        raise ValueError("unexpected fixture")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    counts = Counter()
    print("base saved tile timer tick x gravity vy vf raw_y raw_yf raw_vy raw_vf "
          "dx y yf new_vy new_vf state new_tile new_timer vx direction")
    for case in product((144, 160), (0, 9, 16, 25, 28), (0x52, 0x23), (0, 1, 16)):
        rows = list(trace(cpu, ram, *case))
        for row in rows:
            print(*case, *row)
        expected = list(predicted(*case))
        if rows != expected:
            raise ValueError((case, rows, expected))
        pushes = sum(row[9] == 1 for row in rows)
        if pushes != (5 if case[2:] == (0x52, 0) else 3):
            raise ValueError((case, pushes))
        counts[pushes] += 1
    print(sum(counts.values()), dict(counts), file=sys.stderr)


if __name__ == "__main__":
    main()
