# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare stock QuickNES to a CPU write trace from 4-2 wall return to saved pad."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
import hashlib
from itertools import islice
from pathlib import Path
import sys
import tempfile

from check_drop50 import ROOT
from check_wall_clock import cases
from hop_search import state_api
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay


def branches(core_path, path, rom, inputs, trace):
    core = state_api(core_path)
    if trace:
        count = c.c_uint.in_dll(core, "retro_gap_count")
        rows = ((c.c_uint*14)*8192).in_dll(core, "retro_gap_samples")
    pending = deque(inputs[:ROOT])
    ram = None

    def schedule():
        while pending:
            yield pending.popleft()

    def capture(frame, view):
        nonlocal ram
        ram = view

    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as samples:
        for _ in islice(samples, ROOT):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("cannot save 4-2")
        initial = bytes(ram)
        if (initial[0x75f], initial[0x75c], initial[0x86], initial[0x6a0]) != (3, 1, 40, 24):
            raise ValueError("unexpected opening")
        for seed, pads in cases(inputs[ROOT:]):
            if not core.retro_unserialize(saved, size) or bytes(ram) != initial:
                raise ValueError("cannot restore 4-2")
            pending.extend(pads)
            for tick, pad in enumerate(pads):
                if trace:
                    count.value = 0
                next(samples)
                events = []
                if trace:
                    if count.value > len(rows):
                        raise ValueError(("overflow", seed, tick))
                    events = [tuple(rows[i]) for i in range(count.value)]
                yield (seed, tick, pad, bytes(ram)), events


def unpack(row):
    return (*divmod(row[6], 256), *divmod(row[7], 256), *row[8:11])


def check(stock, traced, rom):
    prg = rom[16:32784]
    totals, writes, controls = Counter(), Counter(), Counter()
    print("seed tick p1 p2 path pc op addr x y pos height speed fall state swim mode freeze spring")
    frames = 0
    for (ref, _), (sample, events) in zip(stock, traced, strict=True):
        seed, tick, pads, _ = sample
        if ref != sample:
            raise ValueError(("stock mismatch", seed, tick))
        frames += 1
        if tick == 0:
            start = None
            path = "opening"
        for row in events:
            pc, op, addr = row[:3]
            if not 0x8000 <= pc < 0xfffe or prg[pc-0x8000] != op:
                raise ValueError(("opcode", seed, tick, row))
            if pc == 0xb0e9:
                if start:
                    totals[path, 463 <= start[5] <= 478] += 1
                    changed = {addr for addr, old, new in zip(
                        (0xce, 0x416, 0x9f, 0x433, 0x70a, 0x1d, 0x704),
                        unpack(start), unpack(row), strict=True) if old != new}
                    if changed - dirty:
                        raise ValueError(("unlogged change", seed, tick, start, row))
                start = None
                path = "ordinary"
            elif pc == 0xdd41:
                path = "foot"
            elif pc == 0xdf4b:
                if path != "foot":
                    path = "side"
            elif pc == 0xb15d:
                if start:
                    raise ValueError(("duplicate return", seed, tick))
                start, dirty = row, set()
            elif start:
                writes[path, hex(pc), hex(addr), 463 <= start[5] <= 478] += 1
                dirty.add(addr)
            else:
                controls[hex(addr)] += 1
            print(seed, tick, *pads, path, hex(pc), hex(op), hex(addr), *row[3:])
    if frames != 129*240 or not totals or not controls["0x9f"] or not controls["0x416"]:
        raise ValueError(("missing control", frames, totals, controls))
    print(frames, totals, writes, controls, file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "traced", "rom", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    inputs = read_movie(args.maru, rom)[2:2+ROOT+240]
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)/"game.nes"
        path.write_bytes(rom)
        check(branches(args.stock, path, rom, inputs, False),
              branches(args.traced, path, rom, inputs, True), rom)


if __name__ == "__main__":
    main()
