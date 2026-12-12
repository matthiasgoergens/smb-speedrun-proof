"""Enumerate one-tick controller replacements before 8-4's second-room clip."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice
from pathlib import Path
import sys
import tempfile

from check_castle import BOUNDARIES, climb, project
from hop_search import PADS, state_api
from replay import read_movie, read_rom, replay


def sweep(core_path, path, rom, movie, index):
    start = BOUNDARIES[index][1]
    hit = (246, 249)[index]
    fork = hit-26
    pads = read_movie(movie, rom)[2:]
    pending = deque(pads[:start+fork])
    core = state_api(core_path)
    rows = []
    ram = None

    def schedule():
        while pending:
            yield pending.popleft()

    def capture(frame, view):
        nonlocal ram
        ram = view
        rows.append(project(view))

    counts = Counter()
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, start+fork):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        root = rows[-1]
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        for i in range(26):
            for mask in PADS:
                if not core.retro_unserialize(saved, size) or project(ram) != root:
                    raise ValueError("restore failed")
                suffix = pads[start+fork:start+hit+34]
                original = suffix[i] == (mask, 0)
                suffix[i] = mask, 0
                pending.extend(suffix)
                rows.clear()
                for _ in suffix:
                    next(frames)
                contacts = [(fork+j, r[0]-2419*256, r[1]) for j, r in enumerate(rows[:56], 1)
                            if 2418 <= r[0]//256 <= 2421 and 0 <= r[1] < 256
                            and r[3] == 0 and r[4] == 8]
                entry = next((fork+j for j, r in enumerate(rows[:56], 1)
                              if r[4] == 3 and r[0] >= 2436*256), None)
                if original and (entry != hit+21 or not contacts or contacts[0][0] != hit):
                    raise ValueError("unchanged replay failed")
                label = "miss" if not contacts else (
                    "inside" if 0 <= contacts[0][1] < 192 else "outside")
                edge = None
                if contacts:
                    edge = rows[contacts[0][0]-fork+3][0]-2419*256
                if entry is not None:
                    if not contacts or not climb(rows, contacts[0][0]-fork-1, entry-fork-1):
                        raise ValueError(("uncovered climb", movie, i, mask, entry, contacts))
                counts[label, entry is not None, edge is not None and edge < 0] += 1
                print(movie.name, fork+i+1, mask, int(original), label, entry, edge, contacts)
    print(movie.name, counts, file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for index, movie in enumerate((args.happy, args.maru)):
            sweep(args.core, path, rom, movie, index)


if __name__ == "__main__":
    main()
