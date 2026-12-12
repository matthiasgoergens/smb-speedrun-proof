"""Compare stock and instrumented QuickNES and sample collision entry RAM."""

import argparse
from collections import Counter
import ctypes as c
import hashlib
from pathlib import Path
import sys
import tempfile

from check_slots import schedule
from prove_accel import PRG_DIGEST
from replay import read_rom, replay


def measure(stock, traced, path, rom):
    core = c.CDLL(str(traced.resolve()))
    count = c.c_uint.in_dll(core, "retro_smb_count")
    samples = ((c.c_uint * 12) * 64).in_dll(core, "retro_smb_samples")
    offsets = Counter()
    hits = Counter()
    matched = 0
    print("seed frame pad pc mode task world level engine offset player vine slot x y")
    for seed in range(1088, 1152):
        frames = schedule(seed)
        expected = []

        def save(frame, ram):
            expected.append(bytes(ram))

        def compare(frame, ram):
            nonlocal matched
            if bytes(ram) != expected[frame - 1]:
                raise ValueError(f"RAM mismatch at seed {seed}, frame {frame}")
            matched += 1
            if count.value > len(samples):
                raise ValueError("trace overflow")
            for row in samples[:count.value]:
                print(seed, frame, frames[frame - 1][0], hex(row[0]), *row[1:])
                if row[1:6] == [1, 3, 0, 0, 8]:
                    hits[hex(row[0])] += 1
                    if row[0] == 0xDC64:
                        offsets[row[6]] += 1
            count.value = 0

        count.value = 0
        for core_path, capture in [(stock, save), (traced, compare)]:
            for _ in replay(core_path, path, rom, frames, after_frame=capture):
                pass
    print(matched, "paired frames", hits, offsets, file=sys.stderr)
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
        measure(args.stock, args.traced, path, rom)


if __name__ == "__main__":
    main()
