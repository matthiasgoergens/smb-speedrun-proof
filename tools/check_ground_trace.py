"""Trace ground dispatch after the first wall impact in NTSC 4-2.

Use QuickNES builds with quicknes-mask.patch and quicknes-gap.patch.
The first records all PCs, the second records Y and player state at
selected PCs. Match the two executions by frame, RAM and shared events.
"""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from pathlib import Path
import random
import sys
import tempfile

from hop_search import PADS, state_api
from replay import read_movie, read_rom, replay


ROOT = 6783
LENGTH = 24
GROUND, AIR, FEET, HEIGHT, CLEAR = 0xb35d, 0xb3ac, 0xdcf6, 0xdd4b, 0xdd5c
COMMON = {FEET, HEIGHT, CLEAR}


def branches(pads):
    yield pads[ROOT:ROOT+LENGTH]
    for pad in PADS:
        yield [(pad, 0)] * LENGTH
    for seed in range(32):
        rng = random.Random(420240 + seed)
        yield [(rng.choice(PADS), 0) for _ in range(LENGTH)]


def trace(core_path, path, rom, pads, mask):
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
        count.value = 0
        next(frames)
        if not 0 < count.value <= len(log):
            raise ValueError(("invalid trace length", count.value))
        if mask:
            # The mask log contains all instructions on the frame.
            pcs = memoryview(log).cast("B").cast("I")[:count.value*8:8]
            events = tuple(pc for pc in pcs if pc in COMMON or pc in (GROUND, AIR))
        else:
            events = tuple((row[0], row[6], row[9]) for i in range(count.value)
                           if (row := log[i])[0] in COMMON)
        return bytes(ram), events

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
            for trial, inputs in enumerate(branches(pads)):
                if not core.retro_unserialize(saved, size) or bytes(ram) != initial[0]:
                    raise ValueError("restore failed")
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
    if tuple(pc for pc, _, _ in previous) != (HEIGHT, CLEAR):
        return "order"
    if previous[0][1] & 0xf0ff != previous[1][1] or previous[1][1] != y:
        return "snap"
    if mode != 0 or y % 4096 >= 256:
        return "state"
    if not feet:
        return "missing"
    if len(feet) != 1 or feet[0] != y:
        return "height"
    return "ok"


def run(args, path, rom):
    pads = read_movie(args.movie, rom)[2:]
    masks = list(trace(args.mask, path, rom, pads, True))
    stats = Counter()
    print("trial tick pad caller x previous_pc_y_state entry_y mode foot_y writes result")
    for mask, gap in zip(masks, trace(args.gap, path, rom, pads, False), strict=True):
        trial, tick, (pad, _), (ram, pcs) = mask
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
            feet = [y for pc, y, _ in events if pc == FEET]
            result = classify(previous, y0, mode, feet) if dispatch[0] == GROUND else "air"
            stats[result] += 1
            if result == "air" and feet and feet[0] % 4096 >= 1280:
                stats["air_high_offset"] += 1
            print(trial, tick, pad, hex(dispatch[0]), 256*ram[0x6d]+ram[0x86],
                  ",".join(f"{pc:x}/{y}/{m}" for pc, y, m in previous) or "-", y0, mode,
                  ",".join(map(str, feet)) or "-", ",".join(hex(pc) for pc, _, _ in writes) or "-", result)
        previous, y0, mode = writes, 256*ram[0xce]+ram[0x416], ram[0x1d]
    print(args.movie.name, sorted(stats.items()), file=sys.stderr)
    if not stats["ok"] or not stats["air_high_offset"] or stats["ok"]+stats["air"] != 49*LENGTH:
        raise ValueError("ground trace mismatch or missing control")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("mask", "gap", "rom", "movie"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    snap = ((HEIGHT, 4353, 2), (CLEAR, 4097, 2))
    for previous, y, feet, expected in (
            (snap, 4097, [4097], "ok"),
            (snap[::-1], 4097, [4097], "order"),
            (snap, 4097, [4353], "height"),
            (snap, 4353, [4353], "snap"),
            (snap, 4097, [], "missing")):
        if classify(previous, y, 0, feet) != expected:
            raise ValueError("insensitive control")
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        run(args, path, rom)


if __name__ == "__main__":
    main()
