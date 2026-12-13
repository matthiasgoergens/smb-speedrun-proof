"""Vary 4-2 braking and check eight scroll updates after a Down entry."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice, product
from pathlib import Path
from tempfile import TemporaryDirectory

from hop_search import PADS, state_api
from replay import read_movie, read_rom, replay


def observe(r):
    return (r[14], 256*r[109]+r[134], 256*r[0x71a]+r[0x71c], r[0x750], r[0x751],
            r[0x6ff], r[0x3a1], r[0x723], r[0x785], r[0x755], r[0x6de])


def probe(core_path, path, rom, pads, entry):
    core = state_api(core_path)
    pending = deque(pads[:entry-8])
    rows = []

    def schedule():
        while pending:
            yield pending.popleft()

    def capture(frame, r):
        rows.append(observe(r))

    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, entry-8):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        counts = Counter()
        boundary = Counter()
        for masks in product(PADS, repeat=3):
            if not core.retro_unserialize(saved, size):
                raise ValueError("restore failed")
            rows.clear()
            pending.extend((m, 0) for m in masks)
            pending.extend(pads[entry-5:entry+8])
            for _ in range(16):
                next(frames)
            task, x, origin, area, page = rows[7][:5]
            dx = x - rows[6][1]
            after = rows[7:]
            edge = [row[2] for row in after]
            dest = [row[3:5] for row in after]
            if task != 3 or rows[6][0] != 8 or (area, page) != (47, 0):
                label = "other"
            elif dx <= 0:
                label = "still"
            elif any(a >= b for a, b in zip(edge, edge[1:])):
                label = "stall"
            else:
                label = "scroll"
            if label != "other":
                for i, row in enumerate(after):
                    expected = (dx, 0, 0, 0, x-edge[i], 48-i)
                    if (row[:3] != (3, x, origin + i*dx) or row[5:] != expected):
                        raise ValueError(("pipe fields", masks, i, expected, rows))
            if label != "other" and origin == 1216:
                boundary[label] += 1
                if dest[-1] != ((66, 8) if dx > 0 else (47, 0)):
                    raise ValueError((masks, rows))
            counts[label] += 1
            print(*masks, label, task, x, dx, *edge, *dest, *(r[5:] for r in after))
        print(entry, counts, boundary)
        if not boundary["scroll"] or not boundary["still"] or counts["stall"]:
            raise ValueError(counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "movie"):
        parser.add_argument(name, type=Path)
    parser.add_argument("entry", type=int)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    pads = read_movie(args.movie, rom)[2:]
    with TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        probe(args.core, path, rom, pads, args.entry)


if __name__ == "__main__":
    main()
