"""Probe input variations of the two 1-2 clips on QuickNES."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice, product
from pathlib import Path
import sys
import tempfile

from check_turn import CONTROL, END, project
from hop_search import PADS, state_api
from replay import read_movie, read_rom, replay


def sample(r):
    return (*project(r), r[0x785])


def analyse(rows, contact, high):
    x, v, lead, task, world, timer = zip(*rows)
    n = next((i for i in range(contact, END+1) if task[i] == 3 and world[i] == 3), None)
    a = next((i for i in range(contact, END+1) if x[i] >= 2784*256), None)
    if a is None or (n is not None and n <= a):
        return ("bypass" if n else "miss"), n, None
    score = 640*a+512*lead[a]-x[a]
    k = next((i for i in range(contact-5, a) if timer[i] == 16), None)
    if k is None:
        return "no-hit", n, a, score
    r = max(i for i in range(k, a) if timer[i] == 16)
    left = x[k]//256-lead[k]
    info = (n, a, score, k, r, x[k], x[r], left)
    if r+30 > a:
        return "late", *info
    dx = [b-a for a, b in zip(x, x[1:])]
    drop = sum(16*min(40, (152+152*min(i, 34)+456*max(0, i-34))//256)
               for i in range(1, 51))
    walk = 0 if high else 12
    if x[k] > 40*256+drop+640*(k-51-walk)+384*(walk+1):
        return "entry", *info
    if lead[k] < 112 or x[r+15]//256-lead[r+15] != left:
        return "scroll", *info
    if r-k < (14 if high else 7) or x[r]-x[k] < (2432 if high else 1664):
        return "drift", *info
    gain, reserve = (304, 152) if high else (228, 0)
    # Minimal credit needed on each move, backwards from zero.
    bank = 0
    for i in reversed(range(r+1, r+30)):
        bank = max(0, bank + v[i+1]-v[i]-gain)
        if bank > reserve:
            return "credit", *info, i, bank
    if any(dx[i] != 16*(v[i+1]//256) for i in range(r, r+30)):
        return "push", *info
    end = r+30
    if not high:
        if end+14 > a or any(dx[end+i] > 16*min(40, (711+228*(30+i))//256)
                            for i in range(14)):
            return "follow", *info
        end += 14
    if n is None:
        return "checkpoint", *info
    peak = max(range(a, n), key=x.__getitem__)
    if x[peak] < (2816+lead[r+15])*256 or x[n] >= 2861*256:
        return "geometry", *info, peak
    for lo, hi in ((0, 255), (256, 415), (0, 2815)):
        ground = hi == 2815
        t = peak-(17 if ground else 15)
        if t < end or any(z > 640 for z in dx[end:t]):
            continue
        if ground:
            brake = [(2815+416*min(j, 9)+456*max(0, j-9))//256 for j in range(17)]
            back = [min(24, -((208-416*j)//256)) if j <= 21
                    else -((-6144-456*(j-21))//256) for j in range(1, 33)]
            if x[peak]-x[peak+2] > 32:
                continue
        else:
            brake = [(hi+416*j)//256 for j in range(15)]
            back = [-((lo-416*min(j, 15)-456*max(0, j-15)
                       + (380 if j >= 17 else 0))//256) for j in range(1, 28)]
        b = peak + (2 if ground else 0)
        if (b+len(back) <= n and all(dx[peak-1-j] <= 16*min(40,z) for j,z in enumerate(brake))
                and all(-dx[b+j] <= 16*min(40,z) for j,z in enumerate(back))
                and all(-z <= 640 for z in dx[b+len(back):n])):
            return "exit", *info, peak, hi
    return "turn", *info, peak


def edits(pads, fork, retime):
    if retime in ("air", "early"):
        starts = range(1190, 1195) if retime == "air" else range(1173, 1180)
        holds = range(1, 8) if retime == "air" else range(7, 17)
        for jump, hold, turn in product(starts, holds, range(1217, 1225)):
            suffix = pads[CONTROL+fork:]
            suffix[1088-fork-1] = 129, 0
            for k in range(jump, 1290):
                relative = k-turn
                if relative < -3:
                    mask = 257 if k < jump+hold else 1
                elif relative < 0:
                    mask = 129 if relative == -3 else 128
                else:
                    mask = next(m for limit, m in ((1, 192), (6, 320), (30, 64),
                                (31, 65), (32, 128), (38, 320), (41, 64),
                                (59, 0), (100, 32)) if relative < limit)
                suffix[k-fork-1] = mask, 0
            yield (jump, hold, turn), False, suffix
    elif retime:
        for tap, jump, brake, down in product(range(5), range(5), range(5), range(-1, 2)):
            suffix = pads[CONTROL+fork:]
            suffix[1088-fork-1] = 129, 0
            for start, end, shift in ((1182, 1193, tap), (1193, 1217, jump),
                                      (1217, 1283, brake)):
                for k in range(start-shift, end):
                    suffix[k-fork-1] = pads[CONTROL+min(k+shift, end-1)-1]
            for k in range(1283-brake+min(0, down), 1290):
                suffix[k-fork-1] = (65 if k < 1283-brake+down else 32), 0
            yield (tap, jump, brake, down), False, suffix
    else:
        for j in range(26):
            for mask in PADS:
                suffix = pads[CONTROL+fork:]
                original = suffix[j] == (mask, 0)
                suffix[j] = mask, 0
                yield (fork+j+1, mask, int(original)), original, suffix


def sweep(core_path, path, rom, movie, contact, retime=None):
    core = state_api(core_path)
    pads = read_movie(movie, rom)[2:CONTROL+END+2]
    fork = contact-6
    pending = deque(pads[:CONTROL+fork])
    rows = []
    ram = None

    def schedule():
        while pending:
            yield pending.popleft()

    def capture(frame, r):
        nonlocal ram
        ram = r
        if frame >= CONTROL:
            rows.append(sample(r))

    counts = Counter()
    controls = 0
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, CONTROL+fork):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        root = bytes(ram)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        for label, original, suffix in edits(pads, fork, retime):
            if not core.retro_unserialize(saved, size) or bytes(ram) != root:
                raise ValueError("restore failed")
            pending.extend(suffix)
            del rows[fork+1:]
            for _ in suffix:
                next(frames)
            result = analyse(rows, contact, contact == 1085)
            controls += original
            if original and result[0] != "exit":
                raise ValueError(("control", result))
            counts[result[0], result[1] is not None] += 1
            print(movie.name, *label, *result)
    print(movie.name, counts, file=sys.stderr)
    expected = {None: 416, "ground": 375, "air": 280, "early": 560}
    if sum(counts.values()) != expected[retime] or controls != (0 if retime else 26):
        raise ValueError(("incomplete sweep", controls, counts))
    return all(label == "exit" or not success for label, success in counts)


def verify(core, path, rom, movie):
    """Replay both streams from power-on, without restoring a state."""
    pads = read_movie(movie, rom)[2:]
    fork = 1072
    suffix = next(s for label, _, s in edits(pads, fork, "early")
                  if label == (1179, 15, 1224))
    for inputs, expected in ((pads, (1283, 1164, 95696, 3979)),
                             (pads[:CONTROL+fork]+suffix, (1287, 1162, 94528, 3979))):
        rows = []
        def capture(frame, r):
            if frame >= CONTROL:
                rows.append((*sample(r), r[0x772]))

        for _ in replay(core, path, rom, inputs[:3980], after_frame=capture):
            pass
        result = analyse([row[:-1] for row in rows], 1078, False)
        first = next(CONTROL+i for i, row in enumerate(rows)
                     if row[3:5] == (8, 3) and row[-1] == 3 and row[0] == 40*256)
        print(movie.name, *result, first)
        if result[0] != "exit" or (*result[1:4], first) != expected:
            raise ValueError((result, first, expected))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--verify", action="store_true")
    mode.add_argument("--retime", choices=("ground", "air", "early"))
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        if args.verify:
            return verify(args.core, path, rom, args.maru)
        if args.retime:
            ok = [sweep(args.core, path, rom, args.maru, 1078, args.retime)]
        else:
            ok = [sweep(args.core, path, rom, movie, contact)
              for movie, contact in ((args.happy, 1085), (args.maru, 1078))]
        if not all(ok):
            raise SystemExit("uncovered warp entries")


if __name__ == "__main__":
    main()
