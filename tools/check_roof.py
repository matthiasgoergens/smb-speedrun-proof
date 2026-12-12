"""Probe the 4-2 warp room on NTSC QuickNES and export opening checks."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice
from pathlib import Path
import random
import sys
import tempfile

from hop_search import PADS, state_api
from replay import read_movie, read_rom, replay

FORK, END = 370, 530


def project(r):
    x = 65536*r[109] + 256*r[134] + r[1024]
    v = ((r[87]+128) % 256-128)*256 + r[0x705]
    return x, v, r[14], r[0x75f], r[0x33], r[29]


def check(rows):
    x, v, task, world, _, _ = zip(*rows)
    n = next((i for i in range(len(x)) if task[i] == 3 and world[i] == 7), None)
    if n is None:
        return "miss", task[-1], world[-1], x[-1]
    t = next((i for i in range(n) if x[i] >= 957*256), None)
    if t is None or t < 42 or n < t+37 or x[n] >= 813*256:
        return "geometry", t, n, x[n]
    for i in range(32, t):
        if x[i+1]-x[i] > 640:
            return "cap", i, t, n
        if i >= t-10 and (x[i+1]-x[i] > 16*(v[i+1]//256) or
                          (v[i+1] < 6144 and v[i] > max(2815, v[i+1]+416))):
            return "brake", i, t, n, rows[i:i+2]
    push = x[t+11]-x[t-1]-sum(16*(a//256) for a in v[t:t+12])
    if push > 256 or x[t+11] < 957*256:
        return "gap", t, n, push, x[t+11]
    for i in range(t, n):
        dx = x[i+1]-x[i]
        if i < t+28:
            if v[i+1] < max(-6144, v[i]-416) or dx < 16*(v[i+1]//256):
                return "fall", i, t, n, rows[i:i+2]
        elif dx < -640 or (i < t+37 and
                            (v[i+1] < v[i]-456 or dx < 16*(v[i+1]//256))):
            return "land", i, t, n, rows[i:i+2]
    if n < 475:
        raise ValueError(("earlier exit", n))
    return "exit", t, n, v[t], x[t+11], push, x[n]


def run(core_path, path, rom, movie, start, output):
    core = state_api(core_path)
    pads = read_movie(movie, rom)[2:start+END+2]
    root = start+FORK
    rows = []
    ram = None

    def capture(frame, view):
        nonlocal ram
        ram = view
        if frame >= start:
            rows.append(project(view))

    for _ in replay(core_path, path, rom, pads, after_frame=capture):
        pass
    expected = rows.copy()
    if rows[0][:4] != (24*256, 0, 8, 3):
        raise ValueError(rows[0])
    air = False
    for i, (x, v, _, _, face, state) in enumerate(rows[:33]):
        kind = "right" if face == 1 else "jump" if air or state else "other"
        air = bool(state)
        # Translate by 16 pixels for the 1-1 dash checker.
        print(movie.name, i, x+4096, v, kind, file=output)
    rows.clear()
    pending = deque(pads[:root])

    def schedule():
        while pending:
            yield pending.popleft()

    counts = Counter()
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, root):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        for seed in range(-1, 64):
            if not core.retro_unserialize(saved, size) or project(ram) != expected[FORK]:
                raise ValueError("restore failed")
            suffix = pads[root:]
            edit = ()
            if seed >= 0:
                rng = random.Random(seed)
                tick = rng.randint(371, 427)
                length = rng.randint(1, 4)
                mask = rng.choice(PADS)
                j = tick-FORK-1
                if suffix[j:j+length] == [(mask, 0)]*length:
                    mask ^= 128
                suffix[j:j+length] = [(mask, 0)]*length
                edit = tick, length, mask
            pending.extend(suffix)
            del rows[FORK+1:]
            for _ in suffix:
                next(frames)
            if len(rows) != END+1 or (seed < 0 and rows != expected):
                raise ValueError("replay divergence")
            result = check(rows)
            counts[result[0]] += 1
            print(movie.name, seed, *edit, *result)
            if seed == -1 and result[0] != "exit":
                raise ValueError(result)
    print(movie.name, counts, file=sys.stderr)
    return counts["exit"] + counts["miss"] == 65


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru", "openings"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory, args.openings.open("w") as output:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        results = [run(args.core, path, rom, m, start, output)
                   for m, start in ((args.happy, 7245), (args.maru, 7242))]
        if not all(results):
            raise SystemExit("uncovered exits")


if __name__ == "__main__":
    main()
