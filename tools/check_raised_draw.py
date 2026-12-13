# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the NTSC 8-4 column renderer from a prepared object cursor.

Pair terrain 2 with terrain 5 across all 64 enemy occupancy masks and
three initial RAM and register patterns. The control terrain fills the
neighbour's empty cells. Check both 13-row columns and parser state
after each call. The fixtures assume alignment and inactive object slots
on entry. They do not establish that the parser reaches that state.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


def call(cpu, entry, pattern, *, fuel=3000):
    # The 2A03 has no decimal arithmetic. Disable it on py65.
    cpu.a, cpu.x, cpu.y, flags = pattern[:4]
    cpu.p = (flags | cpu.UNUSED) & ~cpu.DECIMAL
    cpu.sp = 0xfd
    cpu.stPushWord(0x3fff)
    cpu.pc = entry
    pcs = Counter()
    for _ in range(fuel):
        if cpu.pc == 0x4000 and cpu.sp == 0xfd:
            return pcs
        if not 0x8000 <= cpu.pc <= 0xffff:
            break
        pcs[cpu.pc] += 1
        cpu.step()
    raise ValueError(("unexpected return", hex(entry), hex(cpu.pc), cpu.sp))


def column(ram, index):
    return tuple(ram[0x5d0 + index + 16*i] for i in range(13))


def draw(cpu, pattern, occupied, terrain):
    ram = cpu.memory
    ram[:2048] = pattern
    ram[0xe7:0xe9] = [0xfc, 0xa3]
    ram[0x6a0] = 23
    ram[0x725:0x729] = [9, 7, terrain, 0]
    ram[0x72a:0x72d] = [9, 0, 54]
    ram[0x730:0x733] = [255]*3
    ram[0x741:0x744] = [3, 0, 0]
    ram[0x74e], ram[0x75f], ram[0x760] = 3, 7, 3
    ram[0x0f:0x15] = [(occupied >> i) & 1 for i in range(6)]

    base = (98,)*8 if terrain == 5 else (98,) + (0,)*7
    neighbour = base + (0, 0, 0, 98, 98)
    pipe = base[:4] + (16, 20, 20, 98) + neighbour[8:]
    for index, expected in ((7, neighbour), (8, pipe)):
        if index == 8:
            call(cpu, 0x92db, pattern)
            # Other routines may reuse zero-page scratch between calls.
            ram[:9] = pattern[32:41]
        pcs = call(cpu, 0x93fc, pattern)
        state = (ram[0x725], ram[0x726], ram[0x6a0], *ram[0x72a:0x72d], *ram[0x730:0x733])
        wanted = ((9, 7, 23, 9, 0, 54, 255, 255, 255) if index == 7
                  else (9, 8, 24, 11, 0, 60, 255, 0, 0))
        if state != wanted or (index == 8 and ram[0x72e:0x730] != [56, 54]):
            raise ValueError(("parser", index, state, ram[0x72d:0x730]))
        if (column(ram, 7) != neighbour or column(ram, index) != expected
                or tuple(ram[0x6a1:0x6ae]) != expected):
            raise ValueError(("tiles", terrain, occupied, index, column(ram, 7), column(ram, index)))
        # Only the first five slots are eligible for a pipe plant.
        plant = index == 8 and occupied & 31 != 31
        if pcs[0x94f7] != 13 or pcs[0x9917] != int(plant):
            raise ValueError(("tile stores or plant", index, occupied, pcs[0x94f7], pcs[0x9917]))
        yield 144+index, state, column(ram, index), pcs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    patterns = [[0]*2048, [255]*2048, [(73*i+19) % 256 for i in range(2048)]]
    print("state order $725 $726 $6a0 $72a $72b $72c $730 $731 $732")
    for terrain in (2, 5):
        states, tiles, lengths = Counter(), Counter(), Counter()
        values = Counter()
        all_pcs = Counter()
        for pattern, occupied in product(patterns, range(64)):
            for col, state, cells, pcs in draw(cpu, pattern, occupied, terrain):
                states[col, state] += 1
                tiles[col, cells] += 1
                values.update(cells)
                lengths[col, sum(pcs.values())] += 1
                all_pcs.update(pcs)
        print("terrain", terrain, "distinct PCs", len(all_pcs), "stores", all_pcs[0x94f7],
              "plant writes", all_pcs[0x9917])
        print("states", dict(states))
        print("columns", dict(tiles))
        print("tile counts", dict(sorted(values.items())))
        print("instructions", dict(sorted(lengths.items())))


if __name__ == "__main__":
    main()
