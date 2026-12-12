"""Compare stock and instrumented QuickNES and sample collision entry RAM."""

import argparse
from collections import Counter
import ctypes as c
import hashlib
from pathlib import Path
import sys
import tempfile

from check_area_cycle import CORE, expected as parser_result
from check_slots import schedule
from prove_accel import PRG_DIGEST
from replay import read_rom, replay


def measure(stock, traced, path, rom, first):
    core = c.CDLL(str(traced.resolve()))
    count = c.c_uint.in_dll(core, "retro_smb_count")
    samples = ((c.c_uint * 19) * 64).in_dll(core, "retro_smb_samples_v4")
    parsers = Counter()
    resets = Counter()
    sources = Counter()
    streaks = Counter()
    accumulated = Counter()
    entries = Counter()
    offsets = Counter()
    hits = Counter()
    matched = 0
    for seed in range(first, first + 64):
        gate = None
        before = None
        last = None
        changes = []
        history = []
        streak = 0
        frames = schedule(seed)
        expected = []

        def save(frame, ram):
            expected.append(bytes(ram))

        def compare(frame, ram):
            nonlocal matched, before, last, streak, gate
            if bytes(ram) != expected[frame - 1]:
                raise ValueError(f"RAM mismatch at seed {seed}, frame {frame}")
            matched += 1
            if count.value > len(samples):
                raise ValueError("trace overflow")
            for row in samples[:count.value]:
                print(seed, frame, frames[frame - 1][0], hex(row[0]), *row[1:])
                pc = row[0]
                if last is not None and row[6] != row[15]:
                    changes.append(hex(row[14]))
                    history.append(hex(row[14]))
                if pc == 0xAF6F and row[1:6] == [1, 3, 0, 0, 8]:
                    if gate is not None or row[16] >= 8:
                        raise ValueError(("unexpected parser entry", seed, frame, row))
                    gate = row
                elif pc == 0xAF92 and gate is not None:
                    task, scroll, ctrl = gate[16], gate[17], gate[12]
                    # The two renderers select buffer 2. Area construction
                    # is predicted to leave the control byte unchanged.
                    after, control, dest, attr = parser_result(task, scroll, ctrl, 6)
                    if dest == CORE:
                        control = ctrl
                    if (row[16], row[12]) != (after, control):
                        raise ValueError(("parser result", seed, frame, gate, row))
                    parsers[hex(dest), attr, ctrl == 6] += 1
                    gate = None
                if pc == 0x80C6:
                    if before is not None:
                        raise ValueError("missing reset exit")
                    before = row
                elif pc == 0x80DE:
                    if before is None:
                        raise ValueError("missing reset entry")
                    secondary = before[12] == 6
                    expected_pair = (before[6], 0) if secondary else (0, before[13])
                    if (row[6], row[13]) != expected_pair or row[12] != 0:
                        raise ValueError((seed, frame, before, row))
                    resets[secondary] += 1
                    streak = streak + 1 if secondary else 0
                    if not secondary:
                        history.clear()
                    last = (secondary, row[6])
                    changes.clear()
                    before = None
                if row[1:6] == [1, 3, 0, 0, 8]:
                    if pc in (0xDC64, 0xBCED, 0xDE05, 0x863F, 0x8F5B, 0xBC43):
                        hits[hex(pc)] += 1
                    if row[0] == 0xDC64:
                        if last is None or before is not None:
                            raise ValueError("unpaired collision")
                        entries[last[0], bool(last[1])] += 1
                        sources.update(changes)
                        streaks[streak] += 1
                        if row[6]:
                            accumulated[tuple(history)] += 1
                        offsets[row[6]] += 1
            count.value = 0

        count.value = 0
        for core_path, capture in [(stock, save), (traced, compare)]:
            for _ in replay(core_path, path, rom, frames, after_frame=capture):
                pass
        if before is not None or gate is not None:
            raise ValueError("incomplete reset or parser call at end of replay")
    print("parsers", parsers, file=sys.stderr)
    print(first, matched, "paired frames", hits, offsets, file=sys.stderr)
    print("resets", resets, "entries", entries, "cursor changes", sources, file=sys.stderr)
    print("secondary streaks", streaks, "nonzero histories", accumulated, file=sys.stderr)
    if matched != 64 * 800 or not offsets or not hits["0xbced"] or max(offsets) > 76:
        raise ValueError("missing calibration or cursor out of range")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("stock", type=Path)
    parser.add_argument("traced", type=Path)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    for core in (args.stock, args.traced):
        print(core, hashlib.sha256(core.read_bytes()).hexdigest(), file=sys.stderr)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        print("seed frame pad pc mode task world level engine offset player vine slot x y "
              "control secondary previous_pc previous_cursor task_number scroll counter")
        for first in (1088, 1152, 1216, 1280, 1344, 1408):
            measure(args.stock, args.traced, path, rom, first)


if __name__ == "__main__":
    main()
