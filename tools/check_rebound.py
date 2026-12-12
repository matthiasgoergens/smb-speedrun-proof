"""Check NTSC 8-2 enemy motion and pole approaches on QuickNES."""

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

CONTROL, FORK, END = 10977, 1160, 1502


def x(r, slot=0):
    return 256*r[0x6d+slot] + r[0x86+slot]


def air(r):
    return 256*r[0xce]+r[0x416], 256*((r[0x9f]+128) % 256-128)+r[0x433]


def check(label, states, counts):
    shots = {}
    stomp = None
    for t in range(FORK+1, END+1):
        p, r = states[t-FORK-1:t-FORK+1]
        if r[14] not in (8, 4, 5):
            print(label, "left", t, r[14])
            counts["left"] += 1
            return
        for i in range(1, 6):
            if not r[14+i]:
                continue
            kind, state = r[21+i], r[29+i]
            if kind == 51 and state == 1 and r[87+i] == 24:
                if p[29+i] == 0:
                    origin = x(p, i)
                    limit = 20016 + 640*(t-32)
                    if origin > 3056 or not (origin+40)*256 <= x(r)*256 <= limit:
                        raise ValueError(("activation", label, t, origin, x(r)))
                    shots[i] = origin, t
                    counts["launch"] += 1
                if i in shots:
                    origin, start = shots[i]
                    if x(r, i)*256 > origin*256 + 255 + 384*(t+1-start):
                        raise ValueError(("motion", label, t, i))
            if x(r, i) > 3385 and kind not in (49, 51):
                raise ValueError(("late enemy", label, t, i, kind))
            if (kind == 51 and state == 32 and p[29+i] == 1 and
                    r[0x9f] == 253 and x(r) > 3385):
                origin, start = shots[i]
                if x(r)-x(r, i) > 12 or r[206] >= 185:
                    raise ValueError(("stomp", label, t, i))
                counts["stomp"] += 1
                stomp = t, i, origin, start, x(r, i), 256*x(r)+r[0x400]
        if r[14] in (4, 5):
            counts["slide" if r[14] == 4 else "low"] += 1
            if r[14] == 5 and states[t-FORK+1][0x746] == 2:
                if stomp is None:
                    raise ValueError(("unexplained skip", label, t))
                hit, i, origin, start, enemy, mario = stomp
                for j in range(hit-FORK, t-FORK):
                    y, v = air(states[j])
                    next_y, next_v = air(states[j+1])
                    if next_y > y+v or next_v < min(1024, v+30):
                        raise ValueError(("gravity", label, j+FORK))
                if (air(r)[1] >= 0 or not 162 <= r[206] <= 167 or
                        mario + 640*(t-hit) < 3446*256 or t-hit > 19 or t < 1478):
                    raise ValueError(("contact", label, t))
                counts["skip"] += 1
                print(label, "skip", start, origin, hit, enemy, mario, t, *air(r))
            else:
                print(label, "other", t, r[14], r[206])
            return
    print(label, "horizon", END, x(r))
    counts["horizon"] += 1


def run(core_path, path, rom, movie):
    core = state_api(core_path)
    pads = read_movie(movie, rom)[2:CONTROL+END+3]
    root = CONTROL+FORK
    baseline = []
    ram = None
    calibrated = False

    def capture(frame, view):
        nonlocal ram
        ram = view
        if frame >= root:
            baseline.append(bytes(view))
        if frame == CONTROL + 1496 and not calibrated:
            if view[14] != 5 or view[206] != 165:
                raise ValueError("unexpected reference contact")
            size = core.retro_serialize_size()
            saved = c.create_string_buffer(size)
            if not size or not core.retro_serialize(saved, size):
                raise ValueError("cannot save pole contact")
            for y in range(162, 168):
                if not core.retro_unserialize(saved, size):
                    raise ValueError("cannot restore pole contact")
                view[206] = y
                core.retro_run()
                print(movie.name, "synthetic", y, view[206], view[0x746], view[0x490])
                if (view[0x746] == 2) != (y >= 165):
                    raise ValueError(("wrong release threshold", y))
            if not core.retro_unserialize(saved, size) or bytes(view) != baseline[-1]:
                raise ValueError("pole controls changed replay")

    for _ in replay(core_path, path, rom, pads, after_frame=capture):
        pass
    calibrated = True
    expected = baseline.copy()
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
            if not core.retro_unserialize(saved, size) or bytes(ram) != expected[0]:
                raise ValueError("restore failed")
            suffix = pads[root:]
            label = f"{movie.name}-{seed}"
            if seed >= 0:
                rng = random.Random(seed)
                tick = rng.randint(1190, 1250) if seed < 32 else rng.randint(1470, 1495)
                length = rng.randint(1, 6)
                mask = rng.choice(PADS)
                start = tick - FORK - 1
                if suffix[start:start+length] == [(mask, 0)]*length:
                    mask ^= 128
                suffix[start:start+length] = [(mask, 0)]*length
                print(label, "edit", tick, length, mask)
            pending.extend(suffix)
            baseline.clear()
            baseline.append(bytes(ram))
            for _ in range(len(suffix)):
                next(frames)
            if seed < 0 and baseline != expected:
                raise ValueError("restored replay diverged from power-on")
            check(label, baseline, counts)
            if seed < 0 and counts["skip"] != 1:
                raise ValueError("missed reference finish")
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
        for movie in (args.happy, args.maru):
            run(args.core, path, rom, movie)


if __name__ == "__main__":
    main()
