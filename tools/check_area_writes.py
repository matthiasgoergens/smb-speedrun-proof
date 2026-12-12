# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Test area parser trace assumptions in ordinary NTSC World 1-1 play."""

import argparse
from collections import Counter, defaultdict
import ctypes as c
import hashlib
from pathlib import Path
import sys
import tempfile

from check_area_cycle import ATTR, CORE, RENDER, expected
from check_slots import schedule
from prove_accel import PRG_DIGEST
from replay import read_rom, replay


def bounded(name, value, limit):
    if value > limit:
        raise ValueError((name, value, limit))
    return name, value


def index_check(row):
    pc, _, _, _, a, x, y, _, high, opcode, base, _, _ = row
    if pc == 0x9664:
        return bounded("objects", a, 46)
    if pc == 0x9743:
        return bounded("styles", a, 2)
    if pc == 0x94F7:
        if high != 5:
            raise ValueError(("block page", high))
        return "block_y", y
    if pc == 0x9A0B:
        if a != 8:
            raise ValueError(("axe selector", a))
        return "axe", a
    if opcode not in (0x99, 0x9D, 0xDE):
        raise ValueError(("unexpected indexed store", hex(pc)))
    i = y if opcode == 0x99 else x
    if base in (0x6A1, 0x6A2):
        return bounded("metatiles", i, 124)
    if base in (0x72D, 0x730, 0x736):
        return bounded("objects_in_progress", i, 60)
    raise ValueError(("unexpected base", hex(pc), hex(base)))


def verify(rows, calls, indices):
    pending = []
    active = False
    for row in rows:
        pc, task, ctrl, scroll = row[:4]
        if pc == 0xAF6F:
            if pending or task >= 8:
                raise ValueError(("unexpected gate", task))
            after, _, dest, attr = expected(task, scroll, ctrl, 6)
            before = task or 8
            control = ctrl
            if dest in (CORE, RENDER):
                pending.append((dest, before))
            if dest:
                pending.append((0x92BF, before))
                if attr:
                    pending.append((ATTR, after))
                pending.append((0x92C7, after))
            pending.append((0xAF92, after))
        elif active == CORE and pc != 0x92BF:
            name, value = index_check(row)
            indices[name][value] += 1
            if name == "axe":
                control = value
        else:
            if not pending or pending.pop(0) != (pc, task) or ctrl != control:
                raise ValueError(("unexpected parser event", hex(pc), task, ctrl))
            if pc in (CORE, RENDER, ATTR):
                active = pc
                if pc != CORE:
                    control = 6
            elif active:
                calls[hex(active)] += 1
                active = False
    if pending:
        raise ValueError("incomplete final gate")


def columns(cpu):
    ram = cpu.memory
    for prior in range(256):
        for current in (0, 15):
            ram[0x6A0], ram[0x726] = prior, current
            cpu.pc, cpu.sp, cpu.p = 0x92DB, 0xFD, cpu.UNUSED
            for _ in range(12):
                if cpu.pc == 0x92F6:
                    break
                cpu.step()
            column = (prior + 1) % 32
            if cpu.pc != 0x92F6 or ram[0x6A0] != column:
                raise ValueError(("column", prior, current))
            ram[6:8] = [0xCC, 0xCC]
            ram[0x6A1:0x6AE] = [(prior + 17 * i) % 256 for i in range(13)]
            cpu.pc = 0x94D6
            offsets = []
            for _ in range(400):
                if cpu.pc == 0x9503:
                    break
                if cpu.pc == 0x94F7:
                    low = column % 16 + (208 if column >= 16 else 0)
                    if ram[6:8] != [low, 5]:
                        raise ValueError(("block pointer", prior, current, ram[6:8]))
                    offsets.append(cpu.y)
                cpu.step()
            if cpu.pc != 0x9503 or offsets != list(range(0, 208, 16)):
                raise ValueError(("block loop", prior, current, offsets))


def indexed_stores(cpu):
    # Walk the actual instruction stream, including both JumpEngine tables.
    # Exercise even the indexed writes absent from the replay corpus.
    from py65.disassembler import Disassembler

    dis = Disassembler(cpu)
    ram = cpu.memory
    todo = [CORE, RENDER, ATTR]
    seen = set()
    writers = set()
    while todo:
        pc = todo.pop()
        if pc in seen:
            continue
        seen.add(pc)
        length, text = dis.instruction_at(pc)
        op = text.split()[0]
        base = ram[pc + 1] + 256 * ram[pc + 2]
        if op in ("???", "BRK"):
            raise ValueError(("bad instruction", hex(pc)))
        if text == "JSR $8e04":
            size = {0x9664: 47, 0x9743: 3}[pc]
            for offset in range(pc + 3, pc + 3 + 2 * size, 2):
                todo.append(ram[offset] + 256 * ram[offset + 1])
            continue
        if op in ("JSR", "JMP", "BCC", "BCS", "BEQ", "BMI", "BNE", "BPL", "BVC", "BVS"):
            todo.append(int(text.split("$")[1], 16))
        if op not in ("JMP", "RTS"):
            todo.append(pc + length)
        if op not in ("STA", "STX", "STY", "INC", "DEC", "ASL", "LSR", "ROL", "ROR"):
            continue
        if "(" in text:
            if pc != 0x94F7 or text != "STA ($06),Y":
                raise ValueError(("unexpected indirect write", hex(pc)))
            continue
        if length != 3 or "," not in text or not 0x600 <= base < 0x800:
            continue
        if not 0x93FC <= pc < 0x9BF6 or ram[pc] not in (0x99, 0x9D, 0xDE):
            raise ValueError(("unprobed indexed write", hex(pc)))
        writers.add(pc)
        limit = 124 if base < 0x700 else 60
        for index in (0, limit):
            cpu.pc, cpu.a, cpu.x, cpu.y = pc, 6, index, index
            ram[base + index] = 7
            ram[0x71F], ram[0x773] = 4, 0
            index_check((pc, 4, 0, 0, 6, index, index, 0, 0, ram[pc], base, 0, 0))
            cpu.step()
            if ram[base + index] != 6 or ram[0x71F] != 4 or ram[0x773] != 0:
                raise ValueError(("indexed boundary", hex(pc), index))
    # The first excluded index really can overwrite each protected byte.
    for pc, index, address in ((0x98D9, 125, 0x71F), (0x9783, 61, 0x773)):
        cpu.pc, cpu.a, cpu.x = pc, 6, index
        ram[address] = 0
        cpu.step()
        if ram[address] != 6:
            raise ValueError(("missing indexed overwrite", hex(pc), index))
    if len(writers) != 26:
        raise ValueError(("indexed coverage", len(writers)))


def controls(prg):
    from py65.devices.mpu6502 import MPU

    cpu = MPU()
    ram = cpu.memory
    ram[0x8000:] = prg
    indexed_stores(cpu)
    columns(cpu)
    for pc, size in ((0x9664, 47), (0x9743, 3)):
        for i in range(size):
            cpu.pc, cpu.sp, cpu.a = pc, 0xFD, i
            ram[4:8] = [0xCC] * 4
            offset = pc + 3 + 2 * i
            target = ram[offset] + 256 * ram[offset + 1]
            for _ in range(20):
                if cpu.pc == 0x8E16:
                    break
                cpu.step()
            if cpu.pc != 0x8E16:
                raise ValueError(("missing indirect jump", pc, i))
            cpu.step()
            scratch = [(pc + 2) % 256, (pc + 2) // 256, target % 256, target // 256]
            if cpu.pc != target or cpu.sp != 0xFD or ram[4:8] != scratch:
                raise ValueError(("dispatch", pc, i, cpu.pc))
    cpu.pc, cpu.a, ram[0x773] = 0x9A09, 0, 6
    cpu.step()
    cpu.step()
    if cpu.pc != 0x9A0E or ram[0x773] != 8:
        raise ValueError("axe selector")

    def check(events):
        verify(events, Counter(), defaultdict(Counter))

    start = [(0xAF6F, 4, 0, 0), (CORE, 4, 0, 0)]
    end = [(0x92BF, 4, 0, 0), (0x92C7, 3, 0, 0), (0xAF92, 3, 0, 0)]
    check(start + end)
    for events in (start, end, start + [(RENDER, 4, 0, 0)] + end,
                   start + [(0x92BF, 3, 0, 0)] + end[1:],
                   start + [(0x92BF, 4, 6, 0)] + end[1:]):
        try:
            check(events)
        except ValueError:
            continue
        raise ValueError("accepted corrupt event sequence")
    for pc, col, limit, base in ((0x9664, 4, 46, 0), (0x9743, 4, 2, 0),
                                 (0x94F7, 8, 5, 0), (0x9408, 5, 124, 0x6A1),
                                 (0x9578, 5, 60, 0x730)):
        row = [pc, 4, 0, 0, 0, 0, 0, 0, 0, 0x9D, base, 0, 0]
        row[col] = limit
        check(start + [row] + end)
        row[col] += 1
        try:
            check(start + [row] + end)
        except ValueError:
            continue
        raise ValueError(("accepted invalid index", hex(pc)))


def check_columns(events, counts):
    previous = None
    column = None
    for frame, row in events:
        pc, task = row[:2]
        block = row[12]
        if pc == 0xAF6F:
            if previous != frame - 1:
                column = None
            previous = frame
            incoming = block
        elif pc == 0x92BF and task in (1, 5):
            column = (incoming + 1) % 32
            if block != column:
                raise ValueError(("column did not wrap", frame, incoming, block))
        elif pc == CORE:
            offsets = []
            counts["initial" if column is None else "linked"] += 1
        elif pc == 0x94F7:
            if block >= 32 or (column is not None and block != column):
                raise ValueError(("column changed", frame, column, block))
            low = block % 16 + (208 if block >= 16 else 0)
            if row[7:9] != (low, 5):
                raise ValueError(("pointer mismatch", frame, block, row[7:9]))
            offsets.append(row[6])
        elif pc == 0x92BF and task in (4, 8):
            if offsets != list(range(0, 208, 16)):
                raise ValueError(("unexpected offsets", frame, offsets))


def measure(stock, traced, path, rom, first):
    core = c.CDLL(str(traced.resolve()))
    count = c.c_uint.in_dll(core, "retro_area_count")
    samples = ((c.c_uint * 13) * 512).in_dll(core, "retro_area_samples")
    calls = Counter()
    indices = defaultdict(Counter)
    columns_seen = Counter()
    matched = 0
    for seed in range(first, first + 64):
        frames = schedule(seed)
        reference = []
        rows = []

        def save(frame, ram):
            reference.append(bytes(ram))

        def compare(frame, ram):
            nonlocal matched
            if bytes(ram) != reference[frame - 1] or count.value > len(samples):
                raise ValueError(("RAM mismatch or trace overflow", seed, frame, count.value))
            matched += 1
            for row in samples[:count.value]:
                print(seed, frame, frames[frame - 1][0], *row)
                rows.append((frame, tuple(row)))
            count.value = 0

        count.value = 0
        for core_path, capture in [(stock, save), (traced, compare)]:
            for _ in replay(core_path, path, rom, frames, after_frame=capture):
                pass
        verify((row for _, row in rows), calls, indices)
        check_columns(rows, columns_seen)
    print(first, matched, calls, columns_seen, {k: (v.total(), max(v)) for k, v in indices.items()}, file=sys.stderr)
    if not columns_seen['linked'] or matched != 64 * 800 or len(calls) != 3 or not all(
        indices[key] for key in ("metatiles", "block_y", "objects", "objects_in_progress")
    ):
        raise ValueError("missing calibration")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("traced", type=Path)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    controls(rom[16:32784])
    for core in (args.stock, args.traced):
        print(core, hashlib.sha256(core.read_bytes()).hexdigest(), file=sys.stderr)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        print("seed frame pad pc task control scroll a x y low high opcode operand column block")
        for first in (1088, 1472, 1536):
            measure(args.stock, args.traced, path, rom, first)


if __name__ == "__main__":
    main()
