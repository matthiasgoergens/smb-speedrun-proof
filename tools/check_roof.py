"""Probe both 4-2 rooms on NTSC QuickNES and export opening checks."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice, product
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


def main_project(r):
    if r[0x3ee] > 1:
        raise ValueError(("block slot", r[0x3ee], project(r)))
    parser = (r[0xe9]+256*r[0xea], r[0x739], r[0x73a], r[0x75f],
              256*r[0x71b]+r[0x71d])
    return (*project(r), 256*r[0x71a]+r[0x71c], r[0x785], r[0x750], r[0x751], parser, r[0x3ee],
            r[0x45], 256*r[0x701]+r[0x702], r[0x703], r[0x700])


def camera(rows, n, window):
    """Find a Lead certificate using the side-collision timer to group hits."""
    x, _, _, _, _, _, edge, timer, area, page, parser, *_ = zip(*rows)

    def lead(i):
        return x[i]//256 - edge[i]

    if edge[n] > 1216 or (area[n], page[n]) != (47, 0):
        return "destination", n, edge[n], area[n], page[n]
    if parser[n] != (0xa105, 15, 5, 3, edge[n]+255):
        return "cursor", n, parser[n]
    groups = []
    for i in range(51, n-5):
        if timer[i] == 16:
            if not groups or i - groups[-1][1] > 15:
                groups.append([i, i])
            else:
                groups[-1][1] = i
    prev, bound = 50, 112
    episodes = []
    for first, last in groups:
        a, b = first-1, max(first+1, last)
        if a < prev or b+21 > n-6 or lead(a) > max(112, bound):
            return "spacing", prev, a, b, lead(a), bound
        if x[first]-x[a] > 384 or x[b]-x[first] > 256*(b-first):
            return "push", a, b, x[first]-x[a], x[b]-x[first]
        trace = recovery(rows, b)
        if trace[0] != "ok":
            return "trace", a, b, trace
        if b <= a+7 and window(b, 21, lambda i: 255+456*(i+1)):
            prev = b+21
        elif b+33 <= n-6 and window(b, 33, lambda i: 304+304*(i+1)):
            prev = b+33
        else:
            return "release", a, b
        bound = lead(prev)
        if bound > lead(a)-1+x[b+15]//256-x[first]//256:
            return "freeze", a, b, bound
        episodes.append((a, b, prev, lead(a), bound))
    if lead(n) > max(112, bound):
        return "scroll", n, lead(n), bound
    if 640*(n-56)-(x[n-6]-x[50]) < 14560 or n < 577:
        raise ValueError(("contradiction to camera bound", n, episodes))
    return "camera", edge[n], lead(n), episodes


def main_room(rows):
    x, _, task, world, *_ = zip(*rows)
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
    brake_loss = 6*640-sum(dx[-6:])
    if brake_loss < 1952:
        raise ValueError(("pipe brake", n, brake_loss, dx[-6:]))
    evidence = camera(rows, n, window)
    if evidence[0] != "camera":
        return evidence
    for a in range(50, n-6-40+1):
        if x[a+19]-x[a] <= 17*256 and reset(a+19):
            return "exit", n, "drift", a, x[n], *evidence
    hits = [a for a in range(50, n-6-23+1) if x[a+2]-x[a] <= 640 and reset(a+2)]
    if hits and hits[-1]-hits[0] >= 23:
        return "exit", n, "twice", hits[0], hits[-1], x[n], *evidence
    return "offset", n, hits


def recovery(rows, b):
    """Check Recovery.Trace for the 21 moves after tick b."""
    if rows[b][1] > 255:
        return "start", b
    for j in range(b, b+21):
        x, v, _, _, face = rows[j][:5]
        y, w, _, _, new = rows[j+1][:5]
        if w > max(0, v)+456:
            return "gain", j
        if 256 <= v < 6400:
            if face == 1 and w > v+228:
                return "right", j
            if new != 1 and w > v+416:
                return "turn", j
        if y-x > max(0, 16*(w//256)):
            return "push" if rows[j+1][7] == 16 else "move", j
    gain = rows[b+15][0]-rows[b][0]
    loss = 640*21-(rows[b+21][0]-rows[b][0])
    if gain > 3280 or loss < 7216:
        raise ValueError(("recovery contradiction", b, gain, loss))
    # A landing can hide the routine used. Check the speed and facing
    # conclusions independently of player state at the frame boundary.
    if loss < 7536 and not any(
            5944 <= rows[b+i][1] < 6400 <= rows[b+i+1][1] and rows[b+i+1][4] == 1
            for i in range(14, 17)):
        raise ValueError(("missing crossing", b, gain, loss))
    v, face = rows[b+1][1], rows[b+1][4]
    w, new = rows[b+2][1], rows[b+2][4]
    turn = not (256 <= v and face == 1 and new != 1 and w > 255)
    if turn and (v < 512 or face == 1) and (gain > 3072 or loss < 7440):
        raise ValueError(("slow release contradiction", b, v, face, gain, loss))
    return "ok", gain, loss


def check_drift(movie, trial, b, seed, j, rows):
    """Screen the land cap using boundary speed as a proxy for motion entry."""
    x, v = rows[j][:2]
    gain = rows[j+1][0]-x
    slow = -40*256 <= v <= 3895
    print(movie.name, "drift-cap", trial, b, seed, j, v, gain, rows[j+1][7])
    if slow and gain > 256:
        raise ValueError(("drift cap", movie.name, trial, b, seed, j, rows[j:j+2]))


def release_sweep(movie, restore, pads, rows, expected, fork):
    """Can the unedited first contact end in the remaining time window?"""
    first = 201
    for k in (1, *range(8, 19)):
        b = first+k
        dx = expected[b][0]-expected[first][0]
        # FreezeSearch.Target before the first recovery update.
        possible = (8 <= k <= 17 and expected[b][1] <= 255 and
                    1808 < dx <= 256*k and 640*k <= dx+6864 and
                    (expected[b][0]+3312)//256-expected[first][0]//256 >= 21)
        # Necessary conditions before reading any more input.
        slip = 256*k-dx
        timing = (possible and k <= 15 and slip <= 1231 and 640*k <= dx+6048
                  and 640*b-expected[b][0] <= 14480
                  and (expected[b][0]+3280)//256-expected[first][0]//256 >= 21)
        print(movie.name, "drift", k, expected[first][0], expected[b][0],
              slip, int(possible), int(timing))
        counts = Counter()
        for buttons, vertical in product(PADS, (0, 16, 32, 48)):
            mask = buttons | vertical
            restore(pads[:b-fork]+[(mask, 0)])
            if rows[b] != expected[b]:
                raise ValueError(("prefix mismatch", b))
            check_drift(movie, "release", b, mask, b, rows)
            new = rows[b+1]
            counts["contact" if new[7] == 16 else "free"] += 1
            survives = possible and (new[1] > 255 or
                                     rows[b][0]-256*(rows[first][0]//256) >= 2464)
            counts["survives"] += int(survives)
            print(movie.name, "release", k, dx, int(possible), expected[b][7],
                  mask, new[7], new[0]-rows[b][0], new[1], rows[b][1], int(survives))
        print(movie.name, "release", k, dx, possible, expected[b][7],
              counts["free"], counts["survives"], file=sys.stderr)


def selector_check(movie, trial, seed, j, rows):
    """Check equality at the boundary and retain the actual table adder."""
    face, moving, v = rows[j][4], rows[j][12], rows[j][1]
    adder, w = rows[j+1][13], rows[j+1][1]
    print(movie.name, "selector", trial, seed, j, face, moving, v, adder, w,
          rows[j+1][4], rows[j][5], rows[j+1][5])
    if 0 <= v <= 255 and face == moving and (adder > 228 or w > 483):
        raise ValueError(("matched release", j, seed, rows[j:j+2]))


def heat_check(movie, seed, rows, b):
    """Compare HeatStep with frame boundaries, including fresh pushes."""
    for i in range(1, 14):
        before, after = rows[b+i:b+i+2]
        v, face, (flag, saved) = before[1], before[4], before[14:16]
        w, new, out = after[1], after[4], after[14]
        if not 256 <= v < 6400:
            status = "range"
        elif saved != v//256:
            status = "stale"
        elif before[12] != 1:
            status = "direction"
        else:
            status = "checked"
        print(movie.name, "heat" if i >= 5 else "early-heat", b, seed, i+1, status, v, w, face, new,
              flag, out, saved, before[12], before[5], after[5])
        if status != "checked":
            continue
        if ((not flag and out) or (face != 1 and new == 1 and out) or
                (not flag and new != 1 and w > v+(152 if face == 1 else 304))):
            raise ValueError(("running flag", movie.name, seed, b, i, before, after))


def flight_check(movie, seed, rows, b, gain, loss):
    """Project the flight theorems onto eligible recovery traces.

    The actual gain and loss imply the same speed bounds as the camera
    and time requirements. Player state is logged separately because
    landings can hide an air call at a frame boundary.
    """
    required = gain > 3072 or loss < 7440
    first = rows[b:b+7]
    speeds = [r[1] for r in first]
    faces = [r[4] for r in first]
    deltas = [speeds[i+1]-speeds[i] for i in range(5)]
    high = deltas[1:].count(416)
    fits = (56 <= speeds[0] <= 255 and speeds[1] >= 512 and
            (speeds[6] > 2643 or (speeds[6] > 2415 and faces[6] != 1)) and
            faces[0] != 1 and all(f == faces[0] for f in faces[1:6]) and
            all(416*i+336 <= speeds[i+1] <= 416*i+711 for i in range(5)) and
            all(first[i+1][0] == (first[i][0]+16*(speeds[i+1]//256)) % 16777216
                for i in range(5)) and
            deltas[0] in (304, 416, 456) and all(d in (304, 416) for d in deltas[1:]) and
            high >= (2 if speeds[1] <= 671 else 1))
    print(movie.name, "flight", b, seed, gain, loss, int(required), int(fits),
          *speeds, *faces, *(r[5] for r in first), *(r[13] for r in first[1:6]))
    seven = (fits and first[5][14] and first[6][14] and faces[6] != 1
             and rows[b+7][4] != 1 and rows[b+7][1] > 2791)
    print(movie.name, "seventh", b, seed, int(required), int(bool(seven)),
          rows[b+7][1], rows[b+7][4], rows[b+7][5])
    gains = [rows[b+i+1][1]-rows[b+i][1] for i in range(1, 7)]
    flags = [rows[b+i][14] for i in range(1, 7)]
    hot = bool(seven) and all(flags) and gains == [416]*6
    print(movie.name, "hot-flight", b, seed, int(required), int(hot), *flags, *gains)
    if required and not hot:
        raise ValueError(("hot-flight", movie.name, b, seed, rows[b:b+8]))


def tail_check(movie, seed, rows, b):
    """Check the final three steps separately to retain the 21-move sample."""
    for j in range(b+21, b+24):
        x, v, _, _, face = rows[j][:5]
        y, w, _, _, new = rows[j+1][:5]
        if (w > max(0, v)+456 or
                (256 <= v < 6400 and
                 ((face == 1 and w > v+228) or (new != 1 and w > v+416)))):
            raise ValueError(("tail acceleration", movie.name, seed, j, v, w))
        if y-x > max(0, 16*(w//256)):
            if rows[j+1][7] != 16:
                raise ValueError(("tail displacement", movie.name, seed, j, x, y, w))
            print(movie.name, "tail-push", b, seed, j)
            return
    loss = 24*640-(rows[b+24][0]-rows[b][0])
    right = rows[b+16][4] == 1
    print(movie.name, "tail", b, seed, loss, int(right), *(r[1] for r in rows[b+15:b+25]))
    if loss < (7552 if right else 7520):
        raise ValueError(("tail price", movie.name, seed, b, loss, right))


def recovery_sweep(movie, restore, pads, rows, expected, fork):
    """Hold the approach fixed and vary each post-contact update."""
    for first in range(fork+1, 500):
        if expected[first][7] != 16 or expected[first-1][7] > 1:
            continue
        last = first
        i = first+1
        while expected[i][7] > 1:
            if expected[i][7] == 16:
                last = i
            i += 1
        b = max(first+1, last)
        counts = Counter()
        for seed in range(-1, 256):
            rng = random.Random(seed)
            suffix = pads[:b-fork+21]
            if seed >= 0:
                length = 21 if seed < 128 else 16
                suffix[-length:] = [(rng.choice(PADS), 0) for _ in range(length)]
            # Preserve the original 21 updates, then extend by three.
            suffix.extend(pads[b-fork+21:b-fork+24] if seed < 0 else
                          [(rng.choice(PADS), 0) for _ in range(3)])
            restore(suffix)
            if rows[b] != expected[b] or (seed < 0 and rows != expected[:b+25]):
                raise ValueError(("release restore", b))
            # Project FastAir onto frame boundaries. A landing may hide
            # the air routine, so retain both states without filtering.
            matches = 0
            selector_check(movie, "recovery", seed, b, rows)
            heat_check(movie, seed, rows, b)
            # Check Call.details even if another push breaks the trace.
            for j in range(b, b+21):
                check_drift(movie, "recovery", b, seed, j, rows)
                v, face = rows[j][1], rows[j][4]
                w, new = rows[j+1][1], rows[j+1][4]
                if ((j == b and w > 483 and new != 1) or
                        (b < j < b+4 and 256 <= v <= 711 and
                         face != 1 and new != 1 and w > 711)):
                    matches += 1
                    print(movie.name, "fast-pattern", b, seed, j+1-b,
                          rows[j+1][0], v, w, face, new, rows[j][5], rows[j+1][5])
                if 256 <= v < 2816 and face == 1 and new != 1:
                    print(movie.name, "turn", b, seed, j, v, new, w)
                    if w > 255:
                        raise ValueError(("turn reset", b, seed, j, rows[j:j+2]))
            result = recovery(rows, b)
            if result[0] == "ok":
                tail_check(movie, seed, rows, b)
                if rows[b][1] >= 0:
                    flight_check(movie, seed, rows, b, *result[1:])
                print(movie.name, "first-speed", b, seed, rows[b+1][1], rows[b+1][4], *result[1:])
            if result[0] == "ok" and rows[b][1] >= 0 and not matches:
                for i, bound in enumerate((711, 939, 1167, 1395), 1):
                    row = rows[b+i]
                    if row[1] > bound or (row[4] != 1 and row[1] > 711):
                        raise ValueError(("four moves", b, seed, i, row))
            counts[result[0]] += 1
            print(movie.name, "recovery", b, seed, *result)
            if result[0] != "ok" and (seed < 0 or result[0] != "push"):
                j = result[1]
                raise ValueError((result, rows[j:j+2]))
        print(movie.name, "recovery", b, counts, file=sys.stderr)


def push_sweep(movie, restore, pads, rows):
    """Test the seven-push relaxation from each unedited first impact."""
    observed = Counter()
    for push, release in product(PADS, repeat=2):
        restore(pads[:21]+[(push, 0)]*7+[(release, 0)]*15)
        if rows[201][7] != 16 or rows[201][0]//256-rows[201][6] != 111:
            raise ValueError("missing impact")
        for j in range(201, 223):
            if 0 <= rows[j][1] <= 255:
                selector_check(movie, "seven", 512*push+release, j, rows)
        lead = rows[223][0]//256-rows[223][6]
        observed[lead] += 1
        print(movie.name, "seven", push, release, rows[208][0]-rows[201][0],
              rows[208][7], rows[223][0]-rows[208][0], rows[223][7], lead)
    print(movie.name, "seven", sorted(observed.items()), file=sys.stderr)


def run(core_path, path, rom, movie, start, output, *, happy_prefix=False):
    roof = output is not None
    observe = project if roof else main_project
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
            rows.append(observe(view))

    for _ in replay(core_path, path, rom, pads, after_frame=capture):
        pass
    expected = rows.copy()
    if happy_prefix:
        positions = tuple(rows[i][0] for i in (201, 209, 210, 211, 212))
        if positions != (119920, 121184, 121440, 121696, 121440) or rows[212][1] != 244:
            raise ValueError(("excludeHappy212 prefix", positions, rows[212][1]))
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

        def restore(suffix):
            if not core.retro_unserialize(saved, size) or observe(ram) != expected[fork]:
                raise ValueError("restore failed")
            pending.extend(suffix)
            del rows[fork+1:]
            for _ in suffix:
                next(frames)
            if len(rows) != fork+1+len(suffix):
                raise ValueError("frame count mismatch")

        for seed in range(-1 if roof else -2, 64):
            suffix = pads[root:]
            edit = ()
            if seed == -2:
                # Hold Right+B from tick 571 to run past the pipe.
                suffix[570-fork:] = [(129, 0)]*(end-570)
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
            restore(suffix)
            if len(rows) != end+1 or (seed == -1 and rows != expected):
                raise ValueError("replay divergence")
            if not roof:
                # The initial value and all changes reconstruct every frame.
                changes = [(i, row[11]) for i, row in enumerate(rows)
                           if not i or rows[i-1][11] != row[11]]
                if seed == -1 and len(changes) < 2:
                    raise ValueError(("missing slot change", movie.name, changes))
                print(movie.name, "slots", seed, *changes)
            if seed == -2:
                i = next(i for i in range(571, end+1) if rows[i][6] > 1216)
                pair = [(r[6], *r[8:10], r[10]) for r in rows[i-1:i+1]]
                print(movie.name, "overrun", i, pair)
                if (pair[0][1:] != (47, 0, (0xa105, 15, 5, 3, pair[0][0]+255)) or
                        pair[1] != (1217, 66, 8, (0xa105, 18, 5, 3, 1472))):
                    raise ValueError(pair)
                continue
            result = check(rows) if roof else main_room(rows)
            if not roof and result[0] == "exit":
                n = result[1]
                motion = [rows[j+1][0]-rows[j][0] for j in range(n-6, n)]
                print(movie.name, "pipe-brake", seed, n, 3840-sum(motion), *motion)
            counts[result[0]] += 1
            print(movie.name, start, seed, *edit, *result)
            if seed == -1 and result[0] != "exit":
                raise ValueError(result)
        if not roof:
            push_sweep(movie, restore, pads[root:], rows)
            release_sweep(movie, restore, pads[root:], rows, expected, fork)
            recovery_sweep(movie, restore, pads[root:], rows, expected, fork)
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
        results.extend(run(args.core, path, rom, m, 6582, None, happy_prefix=m == args.happy)
                       for m in (args.happy, args.maru))
        if not all(results):
            raise SystemExit("uncovered exits")


if __name__ == "__main__":
    main()
