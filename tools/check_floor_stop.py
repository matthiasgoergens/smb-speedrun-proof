# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check NTSC $DCF6 to $DD5E on both sides of a column 29 floor edit.

For each X, Y and packed speed, reuse the same random RAM and registers
across the full Down, coin and floor grid. Every non-negative speed must
snap on floor. Rising and empty-floor controls must retain airborne state.
Any mismatch fails the grid. No upstream reachability is assumed.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
from random import Random
import sys

from py65.devices.mpu6502 import MPU

from check_impede import PRG_DIGEST
from prove_wall_render import frames
from replay import read_rom


SPEEDS = (-1, 0, 1, 1024, 1120, 1136, 1288, 1295)


def observe(cpu, initial, registers, tiles, x, y, speed, down, coin, floor):
    m = cpu.memory
    m[:2048] = initial
    m[0x5dd:0x6ad:16] = tiles
    if not coin:
        m[0x67d] = 0
    if not floor:
        m[0x68d] = 0
    m[0x6d], m[0x86] = divmod(x, 256)
    m[0xce], m[0xb5] = y, 1
    m[0x9f], m[0x433] = divmod(speed % 65536, 256)
    m[0x1d] = 1 if speed < 0 else 2
    m[0x754], m[0xeb], m[0x70e], m[0x0b] = 1, 14, 0, 4*down
    cpu.pc, cpu.sp = 0xdcf6, 0xfd
    cpu.a, cpu.x, cpu.y, flags = registers
    cpu.p = (flags | cpu.UNUSED) & ~cpu.DECIMAL

    expected = m[:2048]
    snap = floor and speed >= 0
    if snap:
        expected[0xce] = 176
        for address in (0x1d, 0x9f, 0x433, 0x484):
            expected[address] = 0
    probes = []
    landed = False
    for _ in range(500):
        if cpu.pc == 0xdd5e:
            break
        if cpu.pc in (0xdd01, 0xdd0a):
            probes.append((cpu.y, cpu.a))
        if cpu.pc == 0xdd50:
            landed = True
        cpu.step()
    else:
        raise ValueError(("missed side entry", x, y, speed, down, coin, floor, hex(cpu.pc)))

    tile = 0x54 if floor else 0
    ok = probes == [(15, tile), (16, tile)] and cpu.sp == 0xfd and landed == snap
    # Scratch bytes and stack traffic may differ. Check the rest of RAM,
    # including both vertical speed bytes, mode and the retained Y fraction.
    ok &= m[8:256] == expected[8:256] and m[512:2048] == expected[512:2048]
    out_speed = 256*((m[0x9f]+128) % 256-128) + m[0x433]
    print(x, y, speed, down, coin, floor, *(a for _, a in probes), int(landed),
          m[0xce], m[0x416], out_speed, m[0x1d], ok, sep="\t")
    return ok, landed


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--seed", type=int, default=0xdd50)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    tiles = list(frames(prg, bytes(2048)))[30][1]
    if (tiles[10], tiles[11]) != (0xc2, 0x54):
        parser.error("unexpected column 29")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rng = Random(args.seed)
    counts = Counter()
    print("x y speed down coin floor left right landed out_y frac out_speed mode ok".replace(" ", "\t"))
    for x, y, speed in product(range(461, 468), range(176, 181), SPEEDS):
        initial, registers = rng.randbytes(2048), rng.randbytes(4)
        for down, coin, floor in product((0, 1), repeat=3):
            ok, landed = observe(cpu, initial, registers, tiles, x, y, speed, down, coin, floor)
            counts["floor" if floor else "empty", "landed" if landed else "skipped"] += 1
            counts["mismatches"] += not ok
    print(args.seed, dict(counts), file=sys.stderr)
    if counts["mismatches"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
