"""Check the block slot at NTSC frame boundaries on generated input schedules."""

import argparse
from collections import Counter
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from prove_accel import PRG_DIGEST
from replay import read_rom, replay


def schedule(seed):
    rng = random.Random(seed)
    pads = [(0, 0)] * 194
    pads[39] = (8, 0)
    while len(pads) < 800:
        pad = rng.choice([129, 129, 129, 385, 385, 128, 193, rng.randrange(512) & ~8])
        pads.extend([(pad, 0)] * rng.randint(1, 12))
    return pads[:800]


def measure(core, path, rom, seed):
    frames = schedule(seed)
    rows = []

    def capture(frame, ram):
        mode = tuple(ram[i] for i in (0x770, 0x772, 0x75F, 0x75C, 0x0E))
        rows.append((frame, frames[frame - 1][0], *mode, ram[0x3EE], ram[0x398]))

    for _ in replay(core, path, rom, frames, after_frame=capture):
        pass
    if len(rows) != len(frames):
        raise ValueError(f"short replay at seed {seed}")
    return rows


def check(core, path, rom):
    counts = Counter()
    print("seed frame pad mode task world level engine slot vine")
    for seed in range(1024, 1088):
        rows = measure(core, path, rom, seed)
        previous = None
        for row in rows:
            print(seed, *row)
            if row[2:7] == (1, 3, 0, 0, 8):
                counts["ordinary"] += 1
                counts["invalid"] += int(row[7] > 1)
                counts["toggles"] += int(previous is not None and previous != row[7])
                previous = row[7]
            else:
                previous = None
        counts["title"] += int(rows[27][7:] == (0x1D, 0xE4) and rows[28][7:] == (0, 0))
        counts["initial"] += int(rows[193][2:9] == (1, 3, 0, 0, 8, 0, 0))
    print(dict(counts), file=sys.stderr)
    if counts["invalid"] or counts["title"] != 64 or counts["initial"] != 64 or not counts["toggles"]:
        raise ValueError("unexpected slot or missing calibration")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    print("core SHA256", hashlib.sha256(args.core.read_bytes()).hexdigest(), file=sys.stderr)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        check(args.core, path, rom)


if __name__ == "__main__":
    main()
