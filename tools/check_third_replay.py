# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare third-loop vacancies on the same QuickNES checkpoint.

Start with the input-only replay, then inject six live enemies once.
Expose each slot on each sweep in turn, either for that sweep alone
or permanently. Reject any unexpected rewind time or parser advance.
These RAM interventions do not establish input reachability.
"""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice, product
from pathlib import Path
import tempfile

from check_castle_path import variants
from hop_search import state_api
from replay import read_movie, read_rom, replay


ROOT = 16706
TASKS = (0, 0, 0, 0, 0, 0, 7, 6, 5)


def setup(m, position):
    m[15:21] = [1]*6
    m[22:28] = [13]*6
    if position:
        for i in range(6):
            x = 256*m[0x71a]+m[0x71c]+180+4*i
            m[0x6e+i], m[0x87+i] = divmod(x, 256)
            m[0xb6+i], m[0xcf+i] = 1, 80


def trials():
    yield "inputs", -1, -1, 1
    yield "stale", -1, -1, 2
    yield "full", -1, -1, None
    yield "plant", -1, -1, 2
    for tick, slot in product(range(9), range(6)):
        yield "single", tick, slot, None if tick == 6 else tick+1
        yield "persistent", tick, slot, 8 if tick == 6 else tick+1


def check(core_path, path, rom, pads):
    pending = deque(pads[:ROOT])
    core = state_api(core_path)
    m = None

    def capture(frame, view):
        nonlocal m
        m = view

    def schedule():
        while pending:
            yield pending.popleft()

    counts = Counter()
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, ROOT):
            pass
        root = bytes(m)
        if (m[0x725], m[0x726], m[0x745], m[0x73d], m[15:21]) != (16, 0, 12, 17, [0]*6):
            raise ValueError("unexpected initial checkpoint")
        if 256*m[0x71a]+m[0x71c] != 3729:
            raise ValueError("checkpoint camera differs from Plant.control")
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        for case in trials():
            mode, edit, slot, expected = case
            if not core.retro_unserialize(saved, size) or bytes(m) != root:
                raise ValueError("restore failed")
            if mode != "inputs":
                setup(m, mode != "stale")
            if mode == "plant":
                m[0x72], m[0x8b] = divmod(228*16+8, 256)
            actual = None
            for i, task in enumerate(TASKS):
                if m[0x71f] != task:
                    raise ValueError(("unexpected task", case, i, m[0x71f]))
                if i == edit:
                    m[15+slot] = 0
                elif i == edit+1 and mode == "single":
                    m[15+slot] = 1
                pending.append((129, 0))
                next(frames)
                col = 16*m[0x725]+m[0x726]
                print(mode, edit, slot, ROOT+i+1, task, col, m[0x745], *m[15:21])
                if mode == "plant" and i == 0 and m[15:21] != [1, 1, 1, 1, 0, 1]:
                    raise ValueError(("slot four", m[15:21]))
                if col == 192+(i == 8) and m[0x745] == 0:
                    actual = i+1
                    break
                if col != 256+(i == 8) or m[0x745] != 12:
                    raise ValueError(("unexpected column or flag", case, col, m[0x745]))
            if expected != actual:
                raise ValueError(("rewind", case, actual))
            counts[mode, "cross" if actual is None else "rewind"] += 1
    print(counts)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "movie"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    pads = variants(read_movie(args.movie, rom)[2:])[1]
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"game.nes"
        path.write_bytes(rom)
        check(args.core, path, rom, pads)


if __name__ == "__main__":
    main()
