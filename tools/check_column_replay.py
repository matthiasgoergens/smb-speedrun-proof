# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare the projected 8-4 parser and post-draw cells against QuickNES."""

import argparse
from collections import deque
from contextlib import closing
import ctypes as c
from itertools import islice, product
from pathlib import Path
import tempfile

from check_castle import BOUNDARIES
from hop_search import PADS, state_api
from raised_render import CELLS, FIELDS, snapshots
from replay import read_movie, read_rom, replay


def sweep(core_path, path, rom, expected, movie, index):
    start = BOUNDARIES[index][1]
    pads = read_movie(movie, rom)[2:]
    core = state_api(core_path)
    pending = deque(pads[:start])
    previous = 0
    checking = False
    results = []
    wall = []
    ram = None

    def schedule():
        while pending:
            yield pending.popleft()

    def capture(frame, view):
        nonlocal previous, checking, ram
        ram = view
        if frame < start-140:
            return
        col = view[0x725]*16+view[0x726]
        if not checking and col == 112:
            checking = True
        if not checking:
            return
        if col < previous or col >= 183:
            raise ValueError(("outside first approach", frame, previous, col))
        cursor = [view[a] for a in FIELDS]
        cells = [view[a]+1 for a in CELLS]
        if col != previous and col <= 153:
            want, writes = expected[col]
            if cursor != want or any(w and w != v for w, v in zip(writes, cells, strict=True)):
                raise ValueError(("parser", frame, col, cursor, want, cells, writes))
        if col >= 153 and cells != expected[153][1]:
            raise ValueError(("resident", frame, col, cells))
        x = 256*view[0x6d] + view[0x86]
        if 2419 <= x <= 2422 and view[29] == 0 and view[206] in (96, 112) and not view[0x490] & 1:
            edge = 256*view[0x71a] + view[0x71c]
            if edge+255 < 2432 or not 153 <= col < 176:
                raise ValueError(("wall window", frame, x, edge, col))
            wall.append((edge, col))
        results.append((col, frame))
        previous = col

    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, start):
            pass
        if not checking or previous != 136:
            raise ValueError(("room entry", movie, previous))
        print(movie.name, "pre-control", sorted({col for col, _ in results}))
        original = bytes(ram)
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("could not save")
        for offset, mask in [(-1, 0), *product((0, 40, 80, 120), PADS)]:
            if not core.retro_unserialize(saved, size) or bytes(ram) != original:
                raise ValueError("could not restore")
            previous, checking = 136, True
            results.clear()
            wall.clear()
            trial = pads[start:start+266]
            if offset >= 0:
                trial[offset:offset+16] = [(mask, 0)]*16
            pending.extend(trial)
            for _ in trial:
                next(frames)
            if len(results) != 266 or (offset < 0 and (previous < 153 or not wall)):
                raise ValueError(("incomplete trial", movie, offset, mask, previous))
            print(movie.name, offset, mask, len(results), previous,
                  len({col for col, _ in results if 136 < col <= 153}),
                  sum(col >= 153 for col, _ in results), *wall)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    expected = dict(enumerate(snapshots(rom[16:32784]), 113))
    expected[112] = ([16, 7, 0, 6, 7, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 3, 0, 0, 0], [0]*len(CELLS))
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for index, movie in enumerate((args.happy, args.maru)):
            sweep(args.core, path, rom, expected, movie, index)


if __name__ == "__main__":
    main()
