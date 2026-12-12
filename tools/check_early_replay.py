# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the first fish launch after editing play in the third room.

Edit inputs 41 or 9 frames before the original queue write.
Compare untouched RAM with two synthetic survivors and two occupancy
controls. Observe the dispatch, before the fish speed test. Check missed
queues separately over the same 120-frame horizon.
"""

import argparse
from collections import deque
from contextlib import closing
import ctypes as c
from itertools import islice, product
from pathlib import Path
import tempfile

from check_loop_trace import Event, streams
from hop_search import PADS, state_api
from replay import read_movie, read_rom, replay


ROOT = 16393


def seed(m, mode):
    if mode == "inputs":
        return
    m[20], m[27], m[35] = 1, 20, 32 if mode == "stomp" else 0
    m[0xbb], m[0xd4], m[0xa5] = 1, 104, 0 if mode == "stomp" else 253
    if mode in ("three", "four"):
        for i in range(3 if mode == "three" else 4):
            m[15+i], m[22+i], m[30+i] = 1, 13, 0


def check(path, core_path, rom, pads):
    pending = deque(pads[:ROOT])
    core = state_api(core_path)
    count = c.c_uint.in_dll(core, "retro_loop_count")
    samples = ((c.c_uint * len(Event._fields)) * 512).in_dll(core, "retro_loop_samples")
    m = None

    def capture(frame, view):
        nonlocal m
        m = view
        if count.value > len(samples):
            raise ValueError("trace overflow")
        if frame <= ROOT:
            count.value = 0

    def schedule():
        while pending:
            yield pending.popleft()

    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, ROOT):
            pass
        root = bytes(m)
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        print("delay mask mode queued task live launch")
        edits = [(0, None), *product((0, 32), PADS)]
        modes = ("inputs", "rise", "stomp", "three", "four")
        for (delay, mask), mode in product(edits, modes):
            miss = delay == 0 and mask not in (None, 256, 257, 384, 385, 448, 449)
            if miss and mode != "inputs":
                continue
            if not core.retro_unserialize(saved, size) or bytes(m) != root:
                raise ValueError("restore failed")

            def pad(i):
                return (mask, 0) if mask is not None and delay <= i < delay+12 else pads[ROOT+i]

            for i in range(120):
                pending.append(pad(i))
                next(frames)
                if m[0x6cd] == 20:
                    issue = [Event(*r) for r in samples[:count.value]]
                    count.value = 0
                    break
                count.value = 0
            else:
                if not miss or 16*m[0x725]+m[0x726] != 220:
                    raise ValueError(("missing command", delay, mask, mode))
                print(delay, mask, mode, "miss", m[0xe], 220)
                continue
            if miss or (16*m[0x725]+m[0x726], m[0x71f]) != (221, 3):
                raise ValueError(("queue timing", mask, mode))
            order = [(e.pc, e.page*16+e.col, e.task) for e in issue
                     if e.pc in (0xaf6f, 0x973c)]
            if order != [(0xaf6f, 221, 4), (0x973c, 221, 4)]:
                raise ValueError(("issue", mask, mode, order))
            seed(m, mode)
            live = list(m[15:21])
            first = live.index(0)
            if first != {"three": 3, "four": 4}.get(mode, 0):
                raise ValueError(("occupancy", mask, mode, live))
            pending.append(pad(i+1))
            next(frames)
            events = [Event(*r) for r in samples[:count.value]]
            count.value = 0
            visits = [e for e in events if e.pc in (0xc047, 0xaf10, 0xaf6f)]
            if ([e.pc for e in visits] != [0xc047]*6 + [0xaf10, 0xaf6f]
                    or [e.x for e in visits[:6]] != list(range(6))
                    or any((e.page*16+e.col, e.task) != (221, 3) for e in visits)
                    or any(e.queue != 20 for e in visits[:first+1])
                    or any(e.queue != 0 for e in visits[first+1:])):
                raise ValueError(("sweep", mask, mode, visits))
            hits = [(e.x, e.page*16+e.col, e.task, e.queue) for e in events if e.pc == 0xc138]
            if hits != [(first, 221, 3, 20)] or m[0x6cd] != 0:
                raise ValueError(("dispatch", mask, mode, hits))
            print(delay, mask, mode, ROOT+i+1, hits[0][2], *live, first)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("traced", "rom", "movie"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    pads = next(p for name, p, _ in streams(read_movie(args.movie, rom)[2:]) if name == "repeat")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"game.nes"
        path.write_bytes(rom)
        check(path, args.traced, rom, pads)


if __name__ == "__main__":
    main()
