# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Force possible floor writes in isolation, including unreachable decodes."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU
from py65.disassembler import Disassembler

from check_world_store import incoming
from check_jump_engine import Memory, trial
from prove_accel import PRG_DIGEST
from replay import read_rom

CELL = 0x68d
TILE = 0x54


def absolute(prg):
    cpu = MPU(memory=[0]*32768 + list(prg))
    dis = Disassembler(cpu)
    counts = Counter()
    for i, op in enumerate(prg[:-2]):
        # Derive opcode family and mode independently of the Lean table.
        name, mode = cpu.disassemble[op]
        if mode not in ("abs", "abx", "aby"):
            continue
        if name not in ("STA", "STX", "STY", "INC", "DEC", "ASL", "LSR", "ROL", "ROR"):
            continue
        base = int.from_bytes(prg[i+1:i+3], "little")
        index = (CELL-base) % 2048
        if base >= 8192 or index > (0 if mode == "abs" else 255):
            continue
        # py65 uses flat memory. Initialise and observe the specific mirror.
        addr = base+index
        pc = 0x8000+i
        cpu.pc, cpu.a, cpu.x, cpu.y, cpu.p = pc, TILE, index, index, cpu.UNUSED
        cpu.memory[addr] = 0
        cpu.step()
        value = cpu.memory[addr]
        expected = {"STA": TILE, "INC": 1, "DEC": 255, "ASL": 0, "LSR": 0}
        if cpu.pc != pc+3 or value != expected[name]:
            raise ValueError((hex(pc), name, value))
        kind = "shift" if value == 0 else "dead" if pc == 0xa410 else "blocked"
        if kind == "blocked":
            pending = [pc]
            seen = set()
            while pending:
                dest = pending.pop()
                if dest in seen:
                    continue
                seen.add(dest)
                for edge, src in incoming(cpu, dest):
                    if edge != "next":
                        raise ValueError((hex(dest), edge, hex(src)))
                    pending.append(src)
        print("absolute", hex(pc), name, index, hex(addr), value, kind, sep="\t")
        counts[kind] += 1
    if counts != {"blocked": 9, "dead": 1, "shift": 13}:
        raise ValueError(counts)
    print(dict(counts), file=sys.stderr)
    for a in (82, 210):
        source = MPU(memory=Memory(prg))
        trial(source, 0xb04c, a)
        for pc in (0xa410, 0xa413, 0xa414):
            if source.pc != pc:
                raise ValueError(("path", hex(source.pc), hex(pc)))
            source.step()
        if source.pc != 0xa417 or dis.instruction_at(source.pc)[1] != "???":
            raise ValueError(("unexpected continuation", hex(source.pc)))
        print("dispatch", a, hex(source.pc), hex(source.memory[source.pc]), sep="\t")


def indirect(prg):
    cpu = MPU(memory=[0]*32768 + list(prg))
    m = cpu.memory
    for pc, tile in ((0xb9b3, 0x26), (0xbd49, 0x23), (0xbe33, 0), (0xde1e, 0), (0xe005, 0)):
        for addr in range(CELL-1, CELL+2):
            cpu.pc, cpu.a, cpu.y = pc, TILE, 176
            m[6], m[7] = addr-176-0x500, 5
            m[CELL-1:CELL+2] = [255]*3
            cpu.step()
            cpu.step()
            if cpu.pc != pc+4 or m[addr] != tile or m[CELL] != (tile if addr == CELL else 255):
                raise ValueError((hex(pc), addr, m[CELL]))
            print("literal", hex(pc), hex(addr), m[CELL], sep="\t")
    restored = []
    for slot, col, row, tile in product(range(2), range(32), range(13), (0, 0x23, 0x26, TILE, 0xc4)):
        cpu.pc, cpu.x = 0xbee2, slot
        low = col if col < 16 else 0xd0 + col-16
        addr = 0x500 + low + 16*row
        m[0x3e4+slot], m[0x3e6+slot], m[0x3e8+slot] = row*16, low, tile
        m[addr], m[CELL] = 255, 0
        for _ in range(9):
            cpu.step()
        if cpu.pc != 0xbef6 or m[addr] != tile or m[CELL] != (tile if addr == CELL else 0):
            raise ValueError(("restore", slot, col, row, tile, hex(cpu.pc), m[CELL]))
        if m[CELL] == TILE:
            restored.append((slot, col, row, tile))
        print("restore", slot, col, row, tile, m[CELL], sep="\t")
    if restored != [(0, 29, 11, TILE), (1, 29, 11, TILE)]:
        raise ValueError(restored)
    print("floor restored", restored, file=sys.stderr)


def saved_heads(prg):
    # Carry row and column across omitted calls, and deliberately
    # seed a floor byte in the saved slot regardless of tile type.
    cpu = MPU(memory=[0]*32768 + list(prg))
    m = cpu.memory
    restored = []
    for slot, col, y in product(range(2), range(32), range(14, 206)):
        cpu.pc, cpu.a, cpu.x, cpu.sp = 0x9be1, col, 0, 0xfd
        m[4], m[0xce], m[CELL] = 14, y, 0
        cpu.stPushWord(0xe40a)
        for _ in range(32):
            if cpu.pc == 0xe41a:
                break
            cpu.step()
        if cpu.pc != 0xe41a or cpu.sp != 0xfd:
            raise ValueError(("head", slot, col, y))
        cpu.pc, cpu.x = 0xbd02, slot
        for _ in range(5):
            cpu.step()
        if cpu.pc != 0xbd0d:
            raise ValueError(("save", slot, col, y))
        m[0x3e8+slot] = TILE
        cpu.pc = 0xbee2
        for _ in range(9):
            cpu.step()
        hit = col == 29 and 190 <= y <= 205
        if cpu.pc != 0xbef6 or m[CELL] != (TILE if hit else 0):
            raise ValueError(("linked restore", slot, col, y, m[CELL]))
        if hit:
            restored.append((slot, col, y))
        print("head", slot, col, y, m[0x3e4+slot], m[0x3e6+slot], m[CELL], sep="\t")
    print("linked restores", len(restored), file=sys.stderr)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    image = read_rom(args.rom)[16:32784]
    if hashlib.sha256(image).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    absolute(image)
    indirect(image)
    saved_heads(image)
