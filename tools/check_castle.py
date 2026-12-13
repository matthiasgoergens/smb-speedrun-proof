"""Check NTSC 8-4 room projections on QuickNES and export opening traces."""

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

BOUNDARIES = ((15221, 15915, 16352, 16717, 17587, 17865),
              (15221, 15916, 16356, 16725, 17598, 17879))
TRANSFERS = (170, 170, 170, 174, 0)
STARTS = (40, 1848, 3128, 56, 4152)


def project(r):
    x = 65536*r[109]+256*r[134]+r[1024]
    v = ((r[87]+128) % 256-128)*256 + r[0x705]
    return x, v, r[0x33], r[29], r[14], r[0x770], r[0x772]


def released(x, v, face):
    """Raised.Start allows a larger gain on a ground turn to the right."""
    return ((x < 2419*256 and v <= (1583 if face == 1 else 1543))
            or (x < 2423*256 and v <= 255))


def climb(rows, k, n):
    """Check Raised.Start and Step from the fifth tick through pipe entry."""
    if n < k+5:
        return False
    if not released(*rows[k+5][:3]):
        return False
    for j in range(k+5, n):
        x, v, face = rows[j][:3]
        y, w, new_face = rows[j+1][:3]
        if new_face == 1:
            gain = v + (228 if face == 1 else 456)
        elif face != 1 and v >= 6400:
            gain = v+456
        else:
            gain = max(v-152, min(6399, v+(208 if face == 1 else 416)))
        cap = max(711, gain)
        if j == k+19 and j+1 == n:
            cap = min(cap, max(6399, v-152))
        if w > cap or y-x > 16*(cap//256):
            return False
    return True


def check(room, rows):
    x, v, _, _, engine, mode, task = zip(*rows)
    if room == 5:
        n = next((i for i, m in enumerate(mode) if m == 2), None)
    else:
        delay = TRANSFERS[room-1]
        n = next((i for i in range(len(x)-delay)
                  if engine[i] == (2 if room == 4 else 3) and task[i] == 3
                  and x[i+delay] == 256*STARTS[room] and engine[i+delay] == 8
                  and task[i+delay] == 3), None)
    if n is None:
        return "miss", engine[-1], x[-1]
    if room == 1:
        wrap = next((i for i in range(1, n+1) if x[i-1]-x[i] > 900*256), n+1)
        x = x[:wrap] + tuple(a+1024*256 for a in x[wrap:])
    dx = [x[i+1]-x[i] for i in range(n)]

    def window(a, k, f, sign=1):
        return 0 <= a <= n-k and all(
            sign*dx[a+i] <= 16*min(40, f(i)) for i in range(k))

    if x[0] != STARTS[room-1]*256 or v[0] != 0:
        return "start", room, rows[0]
    if room == 4:
        if x[n] < 1075*256 or max(dx) > 384:
            return "swim", n, x[n], max(dx)
    elif room == 5:
        if x[n] < 4804*256 or max(dx) > 640:
            return "axe", n, x[n], max(dx)
    elif room == 1:
        if x[n] < 1300*256 or max(dx) > 640:
            return "loop", n, x[n], max(dx)
        for k in (30, 26):
            if k == 30 and not window(0, 30, lambda i: min(24, 304*(i+1)//256)):
                continue
            if k == 26 and x[26] >= 61*256:
                continue
            if window(k, 9, lambda i: (6399+456*(i+1))//256):
                return "exit", n, "loop", k, x[n]
        return "landing", n, x[26], x[30]
    elif room == 2:
        for k in range(32, n-4):
            if (2419*256 <= x[k] and max(dx[:k]) <= 640
                    and x[n] >= 2436*256 and climb(rows, k, n)):
                return "exit", n, "clip", k, x[k], x[n]
        return "clip", n, x[n], [(i, a) for i, a in enumerate(x[:n]) if a//256 == 2419]
    else:
        if x[n] >= 3405*256:
            return "pipe", n, x[n]
        for p in range(57, n-26):
            if max(dx[:p]) > 640 or min(dx[p:]) < -640:
                continue
            if x[p] >= 3457*256:
                for lo, hi in ((0, 255), (256, 415)):
                    def brake(i):
                        j = 24-i
                        return (hi+(416*j if j <= 14 else 416*13+456*(j-14)))//256

                    def back(i):
                        j = i+1
                        return -((lo-416*min(j, 15)-456*max(0, j-15)
                                  + (380 if j >= 17 else 0))//256)

                    if window(p-25, 25, brake) and window(p, 27, back, -1):
                        return "exit", n, "air", p, lo, x[p], x[n]
            if min(x[p-6], x[p]) >= 3456*256:
                def skid(i):
                    j = 16-i
                    return (2815+416*min(j, 9)+456*max(0, j-9))//256

                def rest(i):
                    j = i+1
                    if j <= 17:
                        return min(24, -((208-416*j)//256))
                    return -((-6144-456*(j-17)+(228 if j >= 19 else 0))//256)

                if window(p-23, 17, skid) and window(p, 27, rest, -1):
                    return "exit", n, "ground", p, x[p], x[n]
        return "turn", n, max(x[:n]), x[n]
    return "exit", n, x[n]


def check_camera(room, rows, edges):
    """Test the cumulative allowance even on prefixes of abandoned attempts."""
    start = (0, 1792, 3072, 0)[room-1]
    rate = 3 if room == 4 else 5  # half-pixels per frame
    if edges[0] != start or len(rows) != len(edges):
        raise ValueError(("camera start", room, edges[0], len(rows), len(edges)))
    peak = start
    reset = None
    for i, (row, edge) in enumerate(zip(rows, edges)):
        if 2*(edge-start) > rate*i:
            raise ValueError(("camera speed", room, i, edge, start, rate))
        peak = max(peak, edge)
        if reset is None and row[5:] != (1, 3):
            if not i or rows[i-1][4:] != (6, 1, 3) or row[4:] != (0, 1, 0):
                raise ValueError(("unexpected task", room, i, row))
            reset = i
        if reset is None and row[4] == (2 if room == 4 else 3):
            return "pipe", i, peak
    if reset is not None:
        return "reset", len(rows)-1, peak, reset
    return "prefix", len(rows)-1, peak


def corrections(room, rows, edges, end):
    """Minimum subpixel credit for Lookahead.update through the selected prefix."""
    cap = 384 if room == 4 else 640
    return sum(max(0, 256*(edges[i]-edges[i-1]) + rows[i][0]%256 - rows[i-1][0]%256 - cap)
               for i in range(1, end+1) if edges[i] > edges[i-1])


def camera_controls(room, rows, edges):
    # A three-pixel step on land or two in water needs half a pixel
    # unless the incoming fraction already accounts for it.
    probe = [0, 2 if room == 4 else 3]
    if (corrections(room, [(0,), (0,)], probe, 1),
            corrections(room, [(128,), (0,)], probe, 1)) != (128, 0):
        raise ValueError(("camera credit", room))
    # Equality after two frames must pass. One extra pixel must fail.
    limit = edges[0] + (3 if room == 4 else 5)
    trial = [edges[0], edges[0], limit]
    check_camera(room, rows[:3], trial)
    trial[2] += 1
    try:
        check_camera(room, rows[:3], trial)
    except ValueError as error:
        if error.args[0][:3] != ("camera speed", room, 2):
            raise
    else:
        raise ValueError(("missed camera violation", room))


def final_events(records, *, complete=True):
    """Check the first front-enemy spawn. Short trials may never reach it."""
    events = []
    for i, record in enumerate(records):
        cursor, page, latch, active, flags, ids, timer, frenzy, pair, queue, owner = record
        if not active and cursor in (49, 51, 53) and (flags[5] or queue or owner):
            raise ValueError(("sixth slot, queue or owner", i, record))
        if cursor in (49, 51) and (timer or frenzy):
            raise ValueError(("premature frenzy", i, cursor, timer, frenzy))
        if cursor in (49, 51):
            for slot in (0, 1):
                if flags[slot] and (ids[slot], pair[slot]) != (13, 4152+112*slot):
                    raise ValueError(("unexpected occupant", i, slot, flags, ids, pair))
        if not events or cursor != events[-1][1]:
            events.append((i, cursor, page, latch))
        if len(events) >= 3 and not active and cursor == 53:
            if (flags[0], ids[0]) != (1, 21):
                raise ValueError(("flame", i, events, flags, ids))
        if active:
            if (flags[0], ids[0]) != (1, 21):
                raise ValueError(("flame at Bowser", i, events, flags, ids))
            if active != [(1, 4720)] or [row[1:] for row in events] != [
                    (49, 17, 0), (51, 18, 1), (53, 18, 0), (55, 19, 1)]:
                raise ValueError(("front enemy", i, events, active))
            u = events[2][0]
            if records[u-1][4][0] or records[i-1][4][1]:
                raise ValueError(("occupied before spawn", u, i, records[u-1], records[i-1]))
            delays = [row[6] for row in records[u:i+1]]
            if delays != list(range(207, 207-len(delays), -1)):
                raise ValueError(("flame countdown", u, i, delays))
            if any(row[4][1] or row[7] != 21 for row in records[u:i]):
                raise ValueError(("slot 1 before Bowser", u, i))
            empty = [next(j for j, row in enumerate(records) if not row[4][slot])
                     for slot in (0, 1)]
            return events, active, ("flame ticks", i-u), ("empty", empty), ("timer", delays)
    if complete:
        raise ValueError(("missing front enemy", events))
    return events, []


def jump_trials(seed):
    """Generate 250 frames from room entry with one or two 40-frame jumps."""
    run, jump = [(129, 0)], [(385, 0)]*40
    yield "jump", run*seed + jump + run*(210-seed)
    for label, gap in (("double", 20+seed), ("late", 52+seed)):
        yield label, run*21 + jump + run*gap + jump + run*(149-gap)


def run(core_path, path, rom, movie, index, room, output):
    core = state_api(core_path)
    start, end = BOUNDARIES[index][room-1:room+1]
    duration = end-start-TRANSFERS[room-1]
    pads = read_movie(movie, rom)[2:] + [(0, 0)]*256
    pads = pads[:end+24]
    rows = []
    edges = []
    records = []
    ram = None

    def capture(frame, view):
        nonlocal ram
        ram = view
        if frame >= start:
            rows.append(project(view))
            edges.append(256*view[0x71A]+view[0x71C])
            if room == 5:
                active = [(j, 256*view[0x6E+j]+view[0x87+j]) for j in range(6)
                          if view[15+j] == 1 and view[22+j] == 45]
                pair = tuple(256*view[0x6E+j]+view[0x87+j] for j in (0, 1))
                records.append((*view[0x739:0x73C], active, tuple(view[15:21]),
                                tuple(view[22:28]), view[0x78F], view[0x6CB], pair, view[0x6CD], view[0x368]))

    for _ in replay(core_path, path, rom, pads, after_frame=capture):
        pass
    expected = rows.copy()
    expected_edges = edges.copy()
    rows.clear()
    edges.clear()
    expected_records = records.copy()
    records.clear()
    pending = deque(pads[:start])

    def schedule():
        while pending:
            yield pending.popleft()

    counts = Counter()
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, start):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        for seed in range(-1, 64):
            if not core.retro_unserialize(saved, size) or project(ram) != expected[0]:
                raise ValueError("restore failed")
            rng = random.Random(100*room+seed)
            suffix = pads[start:]
            edit = ()
            if 0 <= seed < 32:
                suffix = [(rng.choice(PADS), 0) for _ in range(40)]
            elif seed >= 32:
                i = rng.randint(duration-60, duration-1)
                length, mask = rng.randint(1, 4), rng.choice(PADS)
                if suffix[i:i+length] == [(mask, 0)]*length:
                    mask ^= 128
                suffix[i:i+length] = [(mask, 0)]*length
                edit = i+1, length, mask
            pending.extend(suffix)
            del rows[1:]
            del edges[1:]
            del records[1:]
            for _ in suffix:
                next(frames)
            if seed < 0 and (rows != expected or edges != expected_edges or records != expected_records):
                raise ValueError("replay divergence")
            if room < 5:
                sample = check_camera(room, rows, edges)
                if seed < 0 and sample[:2] != ("pipe", duration):
                    raise ValueError(("camera control", index, room, sample))
                if seed < 0:
                    camera_controls(room, rows, edges)
                print("camera", index, room, seed, *sample, file=sys.stderr)
                credit = corrections(room, rows, edges, sample[1])
                print("credit", index, room, seed, credit, file=sys.stderr)
                if credit > 3*256:
                    raise ValueError(("camera corrections", index, room, seed, credit))
            elif seed < 0 or seed >= 32:
                print("front", index, seed, final_events(records), file=sys.stderr)
            if seed < 32:
                air = False
                for i, (x, v, face, state, *_) in enumerate(rows[:41]):
                    kind = "right" if face == 1 else "jump" if air or state else "other"
                    air = bool(state)
                    print(index, room, seed, i, x, v, kind, file=output)
            if 0 <= seed < 32:
                if room == 5:
                    # Follow each generated opening with 250 running frames.
                    pending.extend([(129, 0)]*250)
                    for _ in range(250):
                        next(frames)
                    print("early", index, seed, final_events(records, complete=False),
                          file=sys.stderr)
                    for label, trial in jump_trials(seed):
                        if not core.retro_unserialize(saved, size) or project(ram) != expected[0]:
                            raise ValueError("jump restore failed")
                        del rows[1:]
                        del edges[1:]
                        del records[1:]
                        pending.extend(trial)
                        for _ in trial:
                            next(frames)
                        require_spawn = label == 'late' and seed == 4
                        print(label, index, seed, final_events(records, complete=require_spawn),
                              file=sys.stderr)
                continue
            result = check(room, rows)
            print(index, room, seed, *edit, *result)
            counts[result[0]] += 1
            if seed < 0 and result[:2] != ("exit", duration):
                print("reference", room, result, file=sys.stderr)
    print(movie.name, room, counts, file=sys.stderr)
    return counts["exit"] + counts["miss"] == 33 and check(room, expected)[:2] == ("exit", duration)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru", "openings"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory, args.openings.open("w") as output:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        results = [run(args.core, path, rom, m, i, room, output)
                   for i, m in enumerate((args.happy, args.maru)) for room in range(1, 6)]
        if not all(results):
            raise SystemExit("uncovered exits")


if __name__ == "__main__":
    main()
