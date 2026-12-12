# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check dry pipe timers after the second entrance to the turnaround.

Hold each input mask for 12 frames immediately after the rewind.
Observe the next 300 frames or stop at the first queued launch.
Only the post-rewind passage has separately observable end-of-frame
timers for each of the two columns of every pipe.
"""

import argparse
from collections import deque
from contextlib import closing
import ctypes as c
from itertools import islice
from pathlib import Path
import tempfile

from check_loop_trace import Event, streams
from hop_search import PADS, state_api
from replay import read_movie, read_rom, replay


ROOT = 16707
SITES = {64: 195, 68: 204, 70: 212}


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
        for mask in (None, *PADS):
            if not core.retro_unserialize(saved, size) or bytes(m) != root:
                raise ValueError("restore failed")
            writes = []
            cached = []
            launch = None
            waiting = False
            for i in range(300):
                pad = (mask, 0) if mask is not None and i < 12 else pads[ROOT+i]
                pending.append(pad)
                next(frames)
                events = [Event(*r) for r in samples[:count.value]]
                count.value = 0
                for e in events:
                    col = 16*e.page+e.col
                    if e.base != 0xa3fc or not 192 <= col <= 221:
                        continue
                    if e.pc == 0x9917:
                        if (e.cursor-2, col) not in SITES.items() or col in [c for c, _ in writes]:
                            raise ValueError(("site", mask, i, e))
                        if e.live or e.x >= 5 or m[0x730+e.slot] != 0:
                            raise ValueError(("fresh", mask, i, e))
                        writes.append((col, e.x))
                        print(mask, ROOT+i+1, "write", col, e.slot, e.x)
                    if e.pc == 0x959d and e.offset in SITES and e.offset < e.cursor:
                        if col != SITES[e.offset]+1 or m[0x730+e.slot] != 255:
                            raise ValueError(("cached", mask, i, e))
                        cached.append(col-1)
                        print(mask, ROOT+i+1, "cached", col, e.slot)
                    if e.pc == 0x973c:
                        if col != 221 or waiting:
                            raise ValueError(("queue", mask, i, e))
                        waiting = True
                    if e.pc == 0xc047 and waiting:
                        if e.queue != 20:
                            raise ValueError(("dropped queue", mask, i, e))
                        if e.live and e.x not in [j for _, j in writes]:
                            raise ValueError(("unaccounted slot", mask, i, e))
                    if e.pc == 0xc138:
                        if not waiting or (e.queue, col, e.task) != (20, 221, 3) or e.x >= 4:
                            raise ValueError(("launch", mask, i, e))
                        waiting = False
                        launch = ROOT+i+1
                        print(mask, launch, "launch", col, e.x)
                if launch is not None:
                    break
            if launch is None:
                print(mask, "miss", 16*m[0x725]+m[0x726], len(writes), len(cached))
            if [c for c, _ in writes] != list(SITES.values()) or cached != list(SITES.values()):
                raise ValueError(("coverage", mask, writes, cached))
            expected = 16896
            if mask in (0, 1):
                expected = 16899
            if mask in (64, 320, 65, 321, 128, 192, 193):
                expected = None
                if 16*m[0x725]+m[0x726] != 220:
                    raise ValueError(("unexpected endpoint", mask))
            if launch != expected or waiting:
                raise ValueError(("unexpected timing", mask, launch))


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
