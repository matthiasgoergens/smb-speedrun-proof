"""Probe both 4-2 rooms on NTSC QuickNES and export opening checks."""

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


def main_room(rows):
    x, _, task, world, _, _ = zip(*rows)
    n = next((i for i in range(len(x)-75) if task[i] == 3 and
              task[i+75] == 8 and x[i+75] == 24*256 and world[i+75] == 3), None)
    if n is None:
        return "miss", task[-1], world[-1], x[-1]
    if n < 56 or x[0] > 40*256 or x[n] < 1348*256:
        return "geometry", n, x[0], x[n]
    dx = [x[i+1]-x[i] for i in range(n)]

    def window(a, k, bound):
        return all(dx[a+i] <= min(640, 16*(bound(i)//256)) for i in range(k))

    def reset(a):
        return window(a, 21, lambda i: 255+456*(i+1))

    if max(dx) > 640 or not window(0, 50, lambda i: 152+152*min(i+1, 34)+456*max(0, i-33)):
        return "opening", n, max(dx)
    if not window(n-6, 6, lambda i: 4095+456*(5-i)):
        return "stop", n, dx[-6:]
    for a in range(50, n-6-40+1):
        if x[a+19]-x[a] <= 17*256 and reset(a+19):
            return "exit", n, "drift", a, x[n]
    hits = [a for a in range(50, n-6-23+1) if x[a+2]-x[a] <= 640 and reset(a+2)]
    if hits and hits[-1]-hits[0] >= 23:
        return "exit", n, "twice", hits[0], hits[-1], x[n]
    return "offset", n, hits


def run(core_path, path, rom, movie, start, output):
    roof = output is not None
    fork, end = (370, 530) if roof else (180, 700)
    core = state_api(core_path)
    pads = read_movie(movie, rom)[2:start+end+2]
    root = start+fork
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
    if roof:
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
            if not core.retro_unserialize(saved, size) or project(ram) != expected[fork]:
                raise ValueError("restore failed")
            suffix = pads[root:]
            edit = ()
            if seed >= 0:
                rng = random.Random(seed)
                if roof:
                    tick = rng.randint(371, 427)
                elif seed < 32:
                    tick = rng.randint(190, 226) if seed < 16 else rng.randint(360, 390)
                else:
                    tick = rng.randint(565, 587)
                length = rng.randint(1, 4)
                mask = rng.choice(PADS)
                j = tick-fork-1
                if suffix[j:j+length] == [(mask, 0)]*length:
                    mask ^= 128
                suffix[j:j+length] = [(mask, 0)]*length
                edit = tick, length, mask
            pending.extend(suffix)
            del rows[fork+1:]
            for _ in suffix:
                next(frames)
            if len(rows) != end+1 or (seed < 0 and rows != expected):
                raise ValueError("replay divergence")
            result = check(rows) if roof else main_room(rows)
            counts[result[0]] += 1
            print(movie.name, start, seed, *edit, *result)
            if seed == -1 and result[0] != "exit":
                raise ValueError(result)
    print(movie.name, start, counts, file=sys.stderr)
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
        results.extend(run(args.core, path, rom, m, 6582, None)
                       for m in (args.happy, args.maru))
        if not all(results):
            raise SystemExit("uncovered exits")


if __name__ == "__main__":
    main()
