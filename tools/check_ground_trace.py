"""Trace ground dispatch after the first wall impact in NTSC 4-2.

Use QuickNES builds with quicknes-mask.patch and quicknes-gap.patch.
The first records all PCs, the second records Y and player state at
selected PCs. Match the two executions by frame, RAM and shared events.
"""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
import hashlib
from pathlib import Path
import random
import subprocess
import sys
import tempfile

from hop_search import PADS, state_api
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay


ROOT = 6783
LENGTH = 24
GROUND, AIR, FEET, HEIGHT, CLEAR = 0xb35d, 0xb3ac, 0xdcf6, 0xdd4b, 0xdd5c
COMMON = {FEET, HEIGHT, CLEAR}
LANDING = (0xdc73, 0xdc86, FEET, 0xdd0a, 0xdd32, 0xdd37, 0xdd47, HEIGHT, 0xdd5a, CLEAR)
MOVE = (0xbf09, 0xbf0c, 0xbf0e)
SPRING = 0x70e
SPRING_SITES = {0xb8ff, 0xb91a, 0xded9}


def branches(pads, first_seed):
    yield pads[ROOT:ROOT+LENGTH]
    for pad in PADS:
        yield [(pad, 0)] * LENGTH
    for seed in range(32):
        rng = random.Random(first_seed + seed)
        yield [(rng.choice(PADS), 0) for _ in range(LENGTH)]


def trace(core_path, path, rom, pads, mask, first_seed, *, keep=0):
    core = state_api(core_path)
    if mask:
        enable = c.c_uint.in_dll(core, "quicknes_mask_enabled")
        count = c.c_uint.in_dll(core, "quicknes_mask_count")
        log = ((c.c_uint*8)*16384).in_dll(core, "quicknes_mask_log")
    else:
        count = c.c_uint.in_dll(core, "retro_gap_count")
        log = ((c.c_uint*15)*8192).in_dll(core, "retro_gap_samples")
    pending = deque(pads[:ROOT])
    ram = None

    def schedule():
        while pending:
            yield pending.popleft()

    def capture(frame, memory):
        nonlocal ram
        ram = memory

    def step():
        # The mask core writes column seven only on indirect stores.
        # Clear stale entries so byte-for-byte replay checks are meaningful.
        if mask:
            c.memset(log, 0, c.sizeof(log))
        count.value = 0
        next(frames)
        if not 0 < count.value <= len(log):
            raise ValueError(("invalid trace length", count.value))
        if mask:
            # The mask log contains all instructions on the frame.
            pcs = memoryview(log).cast("B").cast("I")[:count.value*8:8]
            events = tuple(pc for pc in pcs if pc in LANDING or pc in (GROUND, AIR, 0xb33e))
        else:
            events = tuple((row[0], row[6], row[9], row[7]) for i in range(count.value)
                           if (row := log[i])[0] in COMMON)
        # Also retain the previous movement up to the spring branch.
        stores = None
        spring = None
        if mask:
            pcs = list(pcs)
            if pcs.count(0xb12e) != 1 or pcs.count(0xb15d) != 1:
                raise ValueError("missing player control or collision return")
            stop = pcs.index(0xb12e)
            start = pcs.index(0xb15d)
            if stop >= start:
                raise ValueError("reversed collision return")
            data = memoryview(log).cast("B")
            stores = (bytes(data[:32*stop]), bytes(data[32*start:32*count.value]))
            if pcs.count(MOVE[0]) == pcs.count(0xdd32) == 1:
                move, gate = pcs.index(MOVE[0]), pcs.index(0xdd32)
                if (tuple(pcs[move:move+3]) == MOVE and move < stop < gate < start
                        and pcs[gate:gate+3] == [0xdd32, 0xdd35, 0xdd37]):
                    spring = bytes(data[32*move:32*gate])
        else:
            spring = tuple((row[0], row[13]) for i in range(count.value)
                           if (row := log[i])[0] in COMMON)
        return bytes(ram), events, stores, spring

    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in range(ROOT-1):
            next(frames)
        if mask:
            enable.value = 1
        try:
            initial = step()
            if (ram[0x75f], ram[0x75c], ram[0x6d], ram[0x86], ram[0x785]) not in (
                    (3, 1, 1, 210, 16), (3, 1, 1, 212, 16)):
                raise ValueError("unexpected wall state")
            size = core.retro_serialize_size()
            saved = c.create_string_buffer(size)
            if not size or not core.retro_serialize(saved, size):
                raise ValueError("save failed")
            pending.extend(pads[ROOT:ROOT+LENGTH])
            control = [step() for _ in range(LENGTH)]
            for trial, inputs in enumerate(branches(pads, first_seed)):
                if not core.retro_unserialize(saved, size) or bytes(ram) != initial[0]:
                    raise ValueError("restore failed")
                inputs = list(pads[ROOT:ROOT+keep]) + list(inputs[keep:])
                pending.extend(inputs)
                yield trial, 0, pads[ROOT-1], initial
                for tick, pad in enumerate(inputs, 1):
                    row = step()
                    if not trial and row != control[tick-1]:
                        raise ValueError(("replay mismatch", tick))
                    yield trial, tick, pad, row
        finally:
            if mask:
                enable.value = 0


def classify(previous, y, mode, feet):
    if tuple(pc for pc, _, _, _ in previous) != (HEIGHT, CLEAR):
        return "order"
    if not previous[0][2] or not previous[1][2]:
        return "early_clear"
    if previous[0][1] & 0xf0ff != previous[1][1] or previous[1][1] != y:
        return "snap"
    if mode != 0 or y % 4096 >= 256:
        return "state"
    if not feet:
        return "missing"
    if len(feet) != 1 or feet[0][0] != y:
        return "height"
    if previous[1][3] or feet[0][1]:
        return "speed"
    return "ok"


def gap_stores(prg, block, seen):
    # Standard 6502 RAM stores and read/modify/write instructions.
    # Stack writes stay on page one. Indirect addresses come from
    # the instruction trace, including the effective Y offset.
    data = memoryview(block).cast("I")
    for i in range(0, len(data), 8):
        pc, x, y = data[i:i+3]
        if not 0x8000 <= pc <= 0xfffd:
            raise ValueError(("unexpected PC", pc))
        op, lo, hi = prg[pc-0x8000:pc-0x8000+3]
        if op in (0x81, 0x91):
            addr = data[i+7]
            kind, base, k = "buffer", 0, addr
        elif op in (0x94, 0x95, 0x96, 0x16, 0x36, 0x56, 0x76, 0xd6, 0xf6):
            kind, base, k = "object", lo, y if op == 0x96 else x
            addr = (base+k) % 256
        elif op in (0x99, 0x9d, 0x1e, 0x3e, 0x5e, 0x7e, 0xde, 0xfe):
            kind, base, k = "indexed", lo+256*hi, y if op == 0x99 else x
            addr = (base+k) % 65536
        elif op in (0x84, 0x85, 0x86, 0x06, 0x26, 0x46, 0x66, 0xc6, 0xe6):
            kind, base, k, addr = "fixed", lo, 0, lo
        elif op in (0x8c, 0x8d, 0x8e, 0x0e, 0x2e, 0x4e, 0x6e, 0xce, 0xee):
            addr = lo+256*hi
            kind, base, k = "fixed", addr, 0
        else:
            continue
        if addr < 8192:
            seen[pc, kind, base, k] += 1


def spring_safe(pc, kind, base, k):
    if kind == "fixed":
        return pc not in SPRING_SITES and base % 2048 != SPRING
    if kind == "indexed":
        return base+k < SPRING or (SPRING < base and base+k < 0x800)
    if kind == "buffer":
        return 0x500 <= k < 0x6a0
    return kind == "object"  # Zero-page addressing wraps at 256.


def spring_proofs(prg, seen):
    pages = [int.from_bytes(prg[i:i+256], "little") for i in range(0, len(prg), 256)]
    yield f"def image : List Nat := {pages}"
    yield "set_option maxRecDepth 8192"
    for (pc, kind, base, k), count in sorted(seen.items()):
        i = pc - 0x8000
        word = int.from_bytes(prg[i:i+3], "little")
        args = f"(i := {i}) (w := {word})"
        if kind == "fixed":
            addr = base % 2048
            term = f".fixed {args} (a := {base})"
        elif kind == "indexed":
            addr = (base+k) % 2048
            term = f".indexed {args} (k := {k})"
        elif kind == "buffer":
            addr = k
            term = f".buffer {args}"
        elif kind == "object":
            addr = (base+k) % 256
            term = ".low"
        else:
            raise ValueError(kind)
        yield (f"theorem spring_{pc:x}_{k} : Spring.Store image {addr} := by "
               f"apply Spring.Store{term} <;> (try unfold Gap.fetched) <;> decide +kernel")
        print("spring", hex(pc), kind, base, k, count, file=sys.stderr)


def verify_writes(seen, prg, spring_seen):
    lines = ["import Speedrun.Spring", "open Speedrun.Warps.Skid Speedrun.Warps.Skid.Gap"]
    lines.extend(spring_proofs(prg, spring_seen))
    for (pc, kind, base, k), count in sorted(seen.items()):
        goal = {"fixed": f"{pc} ∉ directSites", "buffer": f"0x500 ≤ {k} ∧ {k} < 0x6a0",
                "object": f"object {base} {k}", "indexed": f"indexed {base} {k}"}[kind]
        proof = "decide +kernel" if kind in ("fixed", "buffer") else f"unfold {kind}; omega"
        lines.append(f"theorem store_{pc:x}_{k} : {goal} := by {proof}")
        print(hex(pc), kind, base, k, count, file=sys.stderr)
    if not seen:
        raise ValueError("no RAM writes recorded")
    with tempfile.TemporaryDirectory() as folder:
        src = Path(folder)/"GroundWrites.lean"
        src.write_text("\n".join(lines)+"\n")
        subprocess.run(["nice", "ionice", "-c", "3", "lake", "env", "lean", str(src)],
                       stdout=sys.stderr, check=True)


def run(args, path, rom):
    pads = read_movie(args.movie, rom)[2:]
    masks = list(trace(args.mask, path, rom, pads, True, args.first_seed))
    stats = Counter()
    seen = Counter()
    spring_seen = Counter()
    prg = rom[16:32784]
    print("trial tick pad caller x previous_pc_y_state_speed entry_y mode foot_y_speed writes spring_stores move_speed_byte result")
    for mask, gap in zip(masks, trace(args.gap, path, rom, pads, False, args.first_seed), strict=True):
        trial, tick, (pad, _), (ram, pcs, blocks, spring) = mask
        events = gap[3][1]
        if mask[:3] != gap[:3] or ram != gap[3][0]:
            raise ValueError(("RAM mismatch", trial, tick))
        if tuple(pc for pc in pcs if pc in COMMON) != tuple(e[0] for e in events):
            raise ValueError(("event mismatch", trial, tick))
        writes = tuple(row for row in events if row[0] in (HEIGHT, CLEAR))
        if tick:
            dispatch = [pc for pc in pcs if pc in (GROUND, AIR)]
            if len(dispatch) != 1:
                raise ValueError(("dispatch", trial, tick, pcs))
            if FEET in pcs and pcs.index(FEET) < pcs.index(dispatch[0]):
                raise ValueError(("probe before caller", trial, tick, pcs))
            feet = [(y, v) for pc, y, _, v in events if pc == FEET]
            result = classify(previous, y0, mode, feet) if dispatch[0] == GROUND else "air"
            spring_count = speed = "-"
            if result == "ok":
                if prior_path != LANDING or pcs.count(0xb33e) != 1 or pcs.index(0xb33e) > pcs.index(GROUND):
                    raise ValueError(("ground path", trial, tick, prior_path, pcs))
                gap_stores(prg, tail, seen)
                gap_stores(prg, blocks[0], seen)
                if (movement is None or flags != ((FEET, 0), (HEIGHT, 0), (CLEAR, 0))
                        or boundary_flag):
                    raise ValueError(("spring path", trial, tick, flags, boundary_flag))
                interval = Counter()
                gap_stores(prg, movement, interval)
                rejected = [key for key in interval if not spring_safe(*key)]
                if not interval or rejected:
                    raise ValueError(("spring stores", trial, tick, rejected))
                spring_count = sum(interval.values())
                speed = memoryview(movement).cast("I")[4]
                spring_seen.update(interval)
            stats[result] += 1
            if result == "air" and feet and feet[0][0] % 4096 >= 1280:
                stats["air_high_offset"] += 1
            print(trial, tick, pad, hex(dispatch[0]), 256*ram[0x6d]+ram[0x86],
                  ",".join(f"{pc:x}/{y}/{m}/{v}" for pc, y, m, v in previous) or "-", y0, mode,
                  ",".join(f"{y}/{v}" for y, v in feet) or "-",
                  ",".join(hex(pc) for pc, _, _, _ in writes) or "-", spring_count, speed, result)
        prior_path = tuple(pc for pc in pcs if pc in LANDING)
        movement, flags, boundary_flag = spring, gap[3][3], ram[SPRING]
        tail = blocks[1]
        previous, y0, mode = writes, 256*ram[0xce]+ram[0x416], ram[0x1d]
    verify_writes(seen, prg, spring_seen)
    print("spring writes", sum(spring_seen.values()), "distinct", len(spring_seen), file=sys.stderr)
    print("writes", sum(seen.values()), "distinct", len(seen), file=sys.stderr)
    print(args.movie.name, sorted(stats.items()), file=sys.stderr)
    if not stats["ok"] or not stats["air_high_offset"] or stats["ok"]+stats["air"] != 49*LENGTH:
        raise ValueError("ground trace mismatch or missing control")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("mask", "gap", "rom", "movie"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--first-seed", type=int, default=420240)
    args = parser.parse_args()
    if (any(spring_safe(pc, "fixed", SPRING, 0) for pc in SPRING_SITES)
            or spring_safe(0, "indexed", SPRING-1, 1)
            or spring_safe(0, "buffer", 0, SPRING)):
        raise ValueError("insensitive spring control")
    snap = ((HEIGHT, 4353, 2, 384), (CLEAR, 4097, 2, 0))
    for previous, y, feet, expected in (
            (snap, 4097, [(4097, 0)], "ok"),
            (snap[::-1], 4097, [(4097, 0)], "order"),
            (snap, 4097, [(4353, 0)], "height"),
            (snap, 4353, [(4353, 0)], "snap"),
            (snap, 4097, [(4097, 1)], "speed"),
            ((snap[0], (CLEAR, 4097, 2, 256)), 4097, [(4097, 0)], "speed"),
            (snap, 4097, [], "missing")):
        if classify(previous, y, 0, feet) != expected:
            raise ValueError("insensitive control")
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        parser.error("expected NTSC cartridge")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        run(args, path, rom)


if __name__ == "__main__":
    main()
