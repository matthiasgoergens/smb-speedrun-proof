"""Stress the NTSC first bonus jump, including delayed running launches."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice, product
from pathlib import Path
import random
import sys
import tempfile

from bonus_exits import Row
from hop_search import state_api
from replay import read_movie, read_rom, replay


ROOT = 653
RIGHT, LEFT, BOTH, RUN, JUMP = 128, 64, 192, 129, 256


def plans():
    for lead in (0, LEFT):
        for delay in range(12):
            fall = [lead] * delay + [RIGHT] * (34 - delay)
            for wait in range(13):
                for turn in (0, 1, 3, 5):
                    if turn > wait:
                        continue
                    ground = [BOTH] * turn + [RUN] * (wait - turn)
                    for hold in (1, 7, 17):
                        yield f"grid-{lead}-{delay}-{wait}-{turn}-{hold}", fall + ground, hold, [RUN]*17
    for seed in range(512):
        rng = random.Random(seed)
        masks = (0, LEFT, BOTH, RIGHT, RUN, LEFT | 1, BOTH | 1)
        wait = rng.randrange(13)
        prefix = []
        while len(prefix) < 34 + wait:
            prefix.extend([rng.choice(masks)] * rng.randint(1, 8))
        yield f"seed-{seed}", prefix[:34 + wait], rng.randint(1, 17), rng.choices(masks, k=17)


def detour(rows, k):
    errors = []
    origin = rows[k]
    if k < 18 or origin.x >= 14 * 256 or origin.speed != 0:
        errors.append("unexpected-catch")
    for i in range(k):
        if rows[i+1].x - rows[i].x < 16 * ((-304 * (i+1)) // 256):
            errors.append(f"retreat-{i}")
    window = 30 if k < 22 else 20 if k < 26 else 12 if k < 30 else 6
    for i in range(window):
        a, b = rows[k+i:k+i+2]
        if a.x >= 52 * 256 or a.y >= 176:
            errors.append(f"early-contact-{i}")
        cap = max(255, a.speed * 256 + a.force) + (456 if i == 0 else 304)
        if b.speed * 256 + b.force > cap:
            errors.append(f"rebuild-v-{i}")
        if b.x > max(15 * 256, a.x + 16 * min(24, cap // 256)):
            errors.append(f"rebuild-x-{i}")
    if rows[k+window].x + 640 * (55 - k - window) >= 65 * 256:
        errors.append("detour-time")
    return f"left-{k}", errors


def check(rows, n):
    errors = []
    catch = next((i for i in range(1, 34) if rows[i].state == 0), None)
    if catch is not None:
        return detour(rows, catch)
    if rows[34].state != 0 or rows[34].y != 176 or any(r.state != 2 for r in rows[:34]):
        errors.append("entry")
    for k in range(n):
        a, b = rows[k:k+2]
        u, v = a.speed * 256 + a.force, b.speed * 256 + b.force
        if k < 12 and b.x - a.x < 16 * ((-304 * (k+1)) // 256):
            errors.append(f"retreat-{k}")
        limit = max(559, u + 152) if k < 34 else max(711, u + (228 if k == 34 else 456))
        if v > limit or (v >= 560 and b.x - a.x < 16 * b.speed):
            errors.append(f"run-in-{k}")
    start = rows[n]
    if start.state != 0 or rows[n+1].state != 1:
        errors.append("launch")
    fast = start.absolute >= 25
    stale = fast and start.speed == 0
    if (fast and not stale and start.speed < 25) or (not fast and abs(start.speed) >= 25):
        errors.append("magnitude")
    wall, last = (9, 14) if fast else (11, 17)
    at, end = rows[n+wall], rows[n+last]
    if not 136 <= at.y < 176:
        errors.append("height")
    if at.x >= 51 * 256 and (at.x >= 51 * 256 + (384 if fast else 128)
                            or (at.speed != 0 if fast else at.speed > 0)):
        errors.append("overlap")
    for i in range(1, last + 1):
        a, b = rows[n+i-1:n+i+1]
        if i < last and b.state == 0:
            errors.append(f"early-landing-{i}")
        if b.speed >= 25 and b.x - a.x < 400:
            errors.append(f"retained-{i}")
        if not fast and (abs(b.speed) > 24 or b.absolute > 24 or b.x - a.x > 384):
            errors.append(f"walk-cap-{i}")
    if fast and n <= 40 and (n < 37 or (not stale and start.x < 9488) or at.speed >= 25):
        errors.append("sprint")
    if fast and n > 40:
        if end.x >= 65 * 256:
            errors.append("late")
    elif end.x >= 60 * 256 or end.speed > 24:
        errors.append("approach")
    if stale:
        return "stale", errors
    return ("early" if n <= 40 else "late") if fast else "low", errors


def measure(core_path, path, rom, movie):
    core = state_api(core_path)
    ram = None

    def capture(_, view):
        nonlocal ram
        ram = view

    fresh = []
    for i, _ in enumerate(replay(core_path, path, rom, movie[:ROOT+51], after_frame=capture), 1):
        if i >= ROOT:
            fresh.append(bytes(ram))
    if len(fresh) != 52 or Row.read(fresh[0]).vy != 600 or Row.read(fresh[-1]).x != 15328:
        raise ValueError("unexpected reference")
    first = [LEFT]*3 + [0]*2 + [LEFT]*13 + [RUN]*33
    from_boot = []
    pads = movie[:ROOT] + [(m, 0) for m in first]
    for i, _ in enumerate(replay(core_path, path, rom, pads, after_frame=capture), 1):
        if i >= ROOT:
            from_boot.append(bytes(ram))
    catch = Row.read(from_boot[18])
    if (catch.x, catch.y, catch.speed, catch.state) != (3568, 112, 0, 0):
        raise ValueError("failed to reproduce the tick-18 catch")
    queue = deque(movie[:ROOT])

    def stream():
        while queue:
            yield queue.popleft()

    totals = Counter()
    with closing(replay(core_path, path, rom, stream(), after_frame=capture)) as samples:
        for _ in islice(samples, ROOT):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")

        def branch(inputs):
            if not core.retro_unserialize(saved, size) or bytes(ram) != fresh[0]:
                raise ValueError("restore failed")
            queue.extend(inputs)
            frames = [bytes(ram)]
            for _ in inputs:
                next(samples)
                frames.append(bytes(ram))
            return frames

        if branch(movie[ROOT:ROOT+51]) != fresh:
            raise ValueError("reference mismatch")
        if branch([(m, 0) for m in first]) != from_boot:
            raise ValueError("saved and power-on left-wall branches differ")
        for name, prefix, hold, air in plans():
            masks = prefix + [mask | (JUMP if i < hold else 0) for i, mask in enumerate(air)]
            rows = list(map(Row.read, branch([(m, 0) for m in masks + [RUN]*10])))
            n = len(prefix)
            group, errors = check(rows, n)
            totals[group] += 1
            totals["failures"] += bool(errors)
            print(name, group, n, hold, rows[n].x, rows[n].speed, rows[n].absolute,
                  *(r.x for r in (rows[n+9], rows[n+11], rows[n+14], rows[n+17])),
                  ",".join(errors) or "ok")
        for i, head in enumerate(product((0, LEFT, RIGHT), repeat=5)):
            masks = list(head) + [LEFT] * 29
            base = list(map(Row.read, branch([(m, 0) for m in masks])))
            k = next((j for j in range(1, 34) if base[j].state == 0), None)
            if k is None:
                continue
            for drive, hold in product((RUN, BOTH, LEFT), (0, 1, 10, 30)):
                pads = masks[:k] + [drive | (JUMP if j < hold else 0) for j in range(33)]
                rows = list(map(Row.read, branch([(m, 0) for m in pads])))
                group, errors = detour(rows, k)
                totals[group] += 1
                totals["failures"] += bool(errors)
                print(f"catch-{i}-{drive}-{hold}", group, k, hold, rows[k].x,
                      rows[k].speed, rows[k].absolute, *(rows[k+j].x for j in (9,11,14,17)),
                      ",".join(errors) or "ok")
        if branch(movie[ROOT:ROOT+51]) != fresh:
            raise ValueError("final reference mismatch")
    print(dict(totals), file=sys.stderr)
    if totals["failures"]:
        raise ValueError("wall assumptions failed")
    if not all(totals[key] for key in ("low", "early", "late", "stale", "left-18", "left-19", "left-22")):
        raise ValueError("incomplete coverage")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("core", "rom", "movie"):
        parser.add_argument(arg, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        measure(args.core, path, rom, read_movie(args.movie, rom)[2:])


if __name__ == "__main__":
    main()
