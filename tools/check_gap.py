# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare stock QuickNES to a CPU write trace from 4-2 wall return to saved pad."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
import hashlib
import random
from itertools import islice
from pathlib import Path
import subprocess
import sys
import tempfile

from check_drop50 import ROOT
from check_wall_clock import cases
from hop_search import PADS, state_api
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay


def reversal_cases(movie):
    # Seed 16 contacts the wall on tick 201. Include lead-in changes
    # as well as reversals immediately following the first impact.
    pads = next(pads for seed, pads in cases(movie) if seed == 16)
    for start in range(195, 203):
        for mask, key in enumerate(PADS):
            yield (start-195)*16 + mask, pads[:start] + [(key, 0)]*(len(pads)-start)


def fresh_cases(movie, base):
    for seed in range(128):
        rng = random.Random(base + seed)
        if seed < 64:
            first = rng.randrange(55, 89)
            second = rng.randrange(124, 156)
            length = rng.randrange(12, 31)
            pads = [(PADS[11 if first <= i < first+24 or second <= i < second+length else 10], 0)
                    for i in range(len(movie))]
        else:
            pads = movie.copy()
        start = rng.randrange(175, 201)
        for i in range(start, start+rng.randrange(3, 19)):
            pads[i] = (rng.choice(PADS), 0)
        yield seed, pads


def branches(core_path, path, rom, inputs, trace, streams):
    core = state_api(core_path)
    if trace:
        count = c.c_uint.in_dll(core, "retro_gap_count")
        rows = ((c.c_uint*15)*8192).in_dll(core, "retro_gap_samples")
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
        for seed, pads in streams(list(inputs[ROOT:])):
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


ABSOLUTE = (0x99, 0x9d, 0x1e, 0x3e, 0x5e, 0x7e, 0xde, 0xfe)
INDIRECT = (0x81, 0x91)
ZERO_PAGE = (0x94, 0x95, 0x96, 0x16, 0x36, 0x56, 0x76, 0xd6, 0xf6)


def verify_ranges(ranges, page=False):
    # Check the entire closed interval, including unseen indices.
    namespace = "PageHistory" if page else "Gap"
    arrays = "array" if page else "indexed"
    lines = ["import Speedrun.PageHistory", f"open Speedrun.Warps.Skid.{namespace}"]
    for (pc, op, base), values in sorted(ranges.items()):
        lo, hi = min(values), max(values)
        print(namespace, hex(pc), hex(op), hex(base), lo, hi, sorted(values.items()), file=sys.stderr)
        if op in INDIRECT:
            goal = "0x500 ≤ k ∧ k < 0x6a0"
            proof = "omega"
        elif op in ZERO_PAGE:
            goal = f"object {base} k"
            proof = "unfold object; omega"
        elif op in ABSOLUTE:
            goal = f"8192 ≤ ({base}+k)%65536 ∨ {arrays} {base} k"
            proof = f"unfold {arrays}; omega"
        else:
            raise ValueError(("unknown index", pc, op))
        lines.append(f"theorem site_{pc:x} (k : Nat) (lo : {lo} ≤ k) (hi : k ≤ {hi}) : "
                     f"{goal} := by {proof}")
    lines.extend(["example : ¬ object 0xb5 0 := by unfold object; omega",
                  "example : ¬ array 0x7ff 182 := by unfold array; omega"] if page else
                 ["example : ¬ object 0x16 7 := by unfold object; omega",
                  "example : ¬ object 0x9f 0 := by unfold object; omega",
                  "example : ¬ indexed 0x416 0 := by unfold indexed; omega",
                  "example : ¬ indexed 0x3b8 94 := by unfold indexed; omega"])
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)/"Observed.lean"
        path.write_text("\n".join(lines)+"\n")
        subprocess.run(["nice", "ionice", "-c", "3", "lake", "env", "lean", str(path)],
                       stdout=sys.stderr, check=True)


def check(stock, traced, rom, streams):
    expected = 129 if streams is cases else 128
    corrections = Counter()
    entries = Counter()
    pages = Counter()
    page_ranges = {}
    forward = Counter()
    prg = rom[16:32784]
    totals, writes, controls = Counter(), Counter(), Counter()
    print("seed tick p1 p2 path pc op addr x y pos height speed fall state swim mode freeze spring page")
    indexed_ops = set(ABSOLUTE + ZERO_PAGE + INDIRECT)
    frames = 0
    ranges = {}
    for (ref, _), (sample, events) in zip(stock, traced, strict=True):
        seed, tick, pads, _ = sample
        if ref != sample:
            raise ValueError(("stock mismatch", seed, tick))
        frames += 1
        if tick == 0:
            start = None
            path = "opening"
            gate_tick = None
            call_x = None
        markers = [row[0] for row in events if row[0] in (0xb0e9, 0xb15d)]
        if markers != [0xb0e9, 0xb15d]:
            raise ValueError(("gap markers", seed, tick, markers))
        probe = None
        for row in events:
            pc, op, addr = row[:3]
            if not 0x8000 <= pc < 0xfffe or prg[pc-0x8000] != op:
                raise ValueError(("opcode", seed, tick, row))
            if pc == 0xdc8c:
                if row[14] != 1:
                    raise ValueError(("page gate", seed, tick, row))
                gate_tick = tick
                print(seed, tick, *pads, path, hex(pc), hex(op), hex(addr), *row[3:])
                continue
            if pc == 0xbf59:
                if gate_tick is not None:
                    pages["gravity", tick-gate_tick, row[14]] += 1
                    if row[14] != 1:
                        raise ValueError(("page changed", seed, tick, row))
                gate_tick = None
                print(seed, tick, *pads, path, hex(pc), hex(op), hex(addr), *row[3:])
                continue
            if addr == 0xb5:
                pages["store", hex(pc), gate_tick is not None] += 1
                if gate_tick is not None:
                    raise ValueError(("page store", seed, tick, row))
                print(seed, tick, *pads, path, hex(pc), hex(op), hex(addr), *row[3:])
                continue
            if gate_tick is not None and op in indexed_ops:
                ix = row[4] if op in (0x91, 0x96, 0x99) else row[3]
                base = prg[pc-0x7fff]
                if op in ABSOLUTE:
                    base += 256*prg[pc-0x7ffe]
                if op not in INDIRECT:
                    dest = (base + ix) % (65536 if op in ABSOLUTE else 256)
                    if addr != (dest % 2048 if dest < 8192 else dest):
                        raise ValueError(("page address", pc, ix, base, addr))
                value = addr if op in INDIRECT else ix
                page_ranges.setdefault((pc, op, base), Counter())[value] += 1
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
            elif pc == 0xdcf6:
                probe = row
            elif pc == 0xdd41:
                if probe is None or probe[6:9] != row[6:9]:
                    raise ValueError(("foot entry", seed, tick, probe, row))
                path = "foot"
            elif pc == 0xdf4b:
                call_x = row[5]
                if path != "foot":
                    path = "side"
            elif pc == 0xb15d:
                if start:
                    raise ValueError(("duplicate return", seed, tick))
                if path == "foot":
                    if call_x is None or abs(row[5] - call_x) != 1:
                        raise ValueError(("foot correction", seed, tick, call_x, row))
                    if probe[6:9] != row[6:9]:
                        raise ValueError(("foot return", seed, tick, probe, row))
                    if 463 <= row[5] <= 478:
                        height, speed, rate = probe[6:9]
                        entries[height > 35348, speed <= 4095, rate, row[5] - call_x] += 1
                    corrections[tick, row[5] - call_x] += 1
                    if row[5] > call_x:
                        forward[seed] += 1
                call_x = None
                start, dirty = row, set()
            elif addr not in (0xce, 0x416, 0x9f, 0x433, 0x70a, 0x1d, 0x704):
                if start:
                    index = row[4] if op in (0x91, 0x96, 0x99) else row[3]
                    operand = prg[pc-0x7fff]
                    if op in ABSOLUTE:
                        operand += 256*prg[pc-0x7ffe]
                    if op not in INDIRECT:
                        effective = (operand + index) % (65536 if op in ABSOLUTE else 256)
                        if addr != (effective % 2048 if effective < 8192 else effective):
                            raise ValueError(("bad address", pc, index, operand, addr))
                    ranges.setdefault((pc, op, operand), Counter())[addr if op in INDIRECT else index] += 1
                continue
            elif start:
                writes[path, hex(pc), hex(addr), 463 <= start[5] <= 478] += 1
                dirty.add(addr)
            else:
                controls[hex(addr)] += 1
            print(seed, tick, *pads, path, hex(pc), hex(op), hex(addr), *row[3:])
    if frames != expected*240 or totals.total() != expected*239 or not controls["0x9f"] or not controls["0x416"]:
        raise ValueError(("missing control", frames, totals, controls))
    print(frames, totals, writes, controls, file=sys.stderr)
    if writes or not totals["foot", True] or not ranges:
        raise ValueError(("unexpected writes or missing controls", writes, totals))
    print("foot corrections", corrections, "forward per stream",
          Counter(forward.values()), file=sys.stderr)
    print("entry Y > 35348, speed <= 4095, rate, direction", entries, file=sys.stderr)
    if streams is reversal_cases and (
            entries != Counter({(True, True, 144, -1): 292, (True, True, 144, 1): 88})
            or corrections != Counter({(201, -1): 128, (202, -1): 68, (202, 1): 60,
                                    (203, -1): 96, (203, 1): 28})
            or Counter(forward.values()) != Counter({1: 32, 2: 28})):
        raise ValueError("reversal control changed")
    print("page intervals", pages, file=sys.stderr)
    if not pages["gravity", 1, 1] or not pages["store", "0xbff3", False] or not page_ranges:
        raise ValueError(("missing page controls", pages))
    verify_ranges(page_ranges, page=True)
    verify_ranges(ranges)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "traced", "rom", "maru"):
        parser.add_argument(name, type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--fresh", action="store_true")
    group.add_argument("--reverse", action="store_true")
    parser.add_argument("--base", type=lambda n: int(n, 0), default=0xb15d0000)
    args = parser.parse_args()
    streams = (lambda movie: fresh_cases(movie, args.base)) if args.fresh else cases
    if args.reverse:
        streams = reversal_cases
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    inputs = read_movie(args.maru, rom)[2:2+ROOT+240]
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)/"game.nes"
        path.write_bytes(rom)
        check(branches(args.stock, path, rom, inputs, False, streams),
              branches(args.traced, path, rom, inputs, True, streams), rom, streams)


if __name__ == "__main__":
    main()
