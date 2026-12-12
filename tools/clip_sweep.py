"""Hold each controller mask at successive offsets after the raised-pipe collision."""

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
    pads = read_movie(movie, rom)[2:]
    pending = deque(pads[:start+hit])
    core = state_api(core_path)
    rows = []
    ram = None

    def schedule():
        while pending:
            yield pending.popleft()

    def capture(frame, view):
        nonlocal ram
        ram = view
        rows.append((*project(view), view[206], view[0x490]))

    counts = Counter()
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, start+hit):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        root = rows[-1]
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        for i in range(21):
            for mask in (PADS if i < 20 else (0,)):
                if not core.retro_unserialize(saved, size) or project(ram) != root[:7]:
                    raise ValueError("restore failed")
                suffix = pads[start+hit:start+hit+i] + [(mask, 0)]*(20-i)
                suffix[-1] = (suffix[-1][0] | 32, 0) if i < 20 else suffix[-1]
                pending.extend(suffix + [(32, 0)]*3)
                rows[:] = [root]
                for _ in range(23):
                    next(frames)
                entry = next((j for j, r in enumerate(rows) if r[4] == 3), None)
                if i == 20 and entry != 21:
                    raise ValueError("reference failed")
                excess = max(rows[j+1][0]-rows[j][0]-16*min(24, (711+416*(j-2))//256)
                             for j in range(4, 20))
                x4 = rows[4][0]-2419*256
                x20 = rows[20][0]-2436*256
                if entry is not None and (entry < 21 or not climb(rows, 0, entry)):
                    raise ValueError(("uncovered", movie.name, i, mask, entry, rows))
                if index == 0 and i == 16 and mask == 129:
                    if (excess, x20, entry) != (48, -16, 21):
                        raise ValueError("missing walking-cap counterexample")
                counts[x4 >= 0, excess > 0, x20 >= 0, entry] += 1
                print(movie.name, i, mask, x4, excess, x20, entry, rows[4][1], rows[4][7])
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
