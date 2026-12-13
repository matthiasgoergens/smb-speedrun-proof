"""Check 4-2 BurstStep and prefix bounds in QuickNES after a wall hit."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from pathlib import Path
import random
import sys
import tempfile

from check_burst_budget import acceleration
from hop_search import PADS, state_api
from replay import read_movie, read_rom, replay


def sample(r):
    return ((256*r[0x6d]+r[0x86])*256+r[0x400],
            ((r[0x57]+128) % 256-128)*256+r[0x705], r[0x33], r[0x785])


def check(before, after):
    x, v, face, _ = before
    y, z, new_face, _ = after
    # The largest admissible raw w is a witness whenever any w works.
    w = max(v, 0) + acceleration(v, "R" if face == 1 else "L", "R" if new_face == 1 else "L")
    if z > max(w, 255):
        return "speed"
    if z >= 256:
        if y-x > 16*(z//256):
            return "retained"
    elif v >= 2816 and y-x > max(0, 16*(w//256)-256):
        return "wall"
    elif w <= 6575 and y-x > 256:
        return "reset"
    return "ok"


def sweep(core_path, path, rom, movie):
    core = state_api(core_path)
    pads = read_movie(movie, rom)[2:]
    queue = deque(pads[:6783])
    rows = []
    ram = None

    def schedule():
        while queue:
            yield queue.popleft()

    def capture(frame, view):
        nonlocal ram
        ram = view
        if frame >= 6783:
            rows.append(sample(view))

    # Deliberately break each clause of the local projection.
    for v, z, dx, expected in ((0, 457, 0, "speed"), (0, 256, 17, "retained"),
                               (2816, 0, 1, "wall"), (0, 0, 257, "reset")):
        if check((0, v, 2, 0), (dx, z, 2, 0)) != expected:
            raise ValueError(("insensitive check", expected))
    # The emulator supplies bytes, whereas the DP uses two facing classes.
    for face, next_face, bound in ((1, 1, 228), (2, 2, 416), (3, 0, 416), (2, 1, 456)):
        for extra, expected in ((0, "ok"), (1, "speed")):
            result = check((0, 256, face, 0), (0, 256+bound+extra, next_face, 0))
            if result != expected:
                raise ValueError(("facing boundary", face, next_face, extra, result))
    rng = random.Random(420016)
    counts = Counter()
    events = Counter()
    print("trial tick pad x v face timer dx gain resets fast_four result")
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        frame = 6783
        for _ in range(frame):
            next(frames)
        root = rows[-1]
        if root not in ((119504, 104, 2, 16), (119920, 216, 1, 16)):
            raise ValueError(("unexpected wall contact", rows))
        print("fork", frame, root, file=sys.stderr)
        queue.clear()
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        original = bytes(ram)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        control = pads[frame:frame+16]
        queue.extend(control)
        for _ in control:
            next(frames)
        reference = rows[-16:]
        trials = [control]
        trials.extend([(rng.choice(PADS), 0) for _ in range(16)] for _ in range(256))
        trials.extend([(pad, 0)]*16 for pad in PADS)
        for trial, seq in enumerate(trials):
            if not core.retro_unserialize(saved, size) or bytes(ram) != original:
                raise ValueError("restore failed")
            queue.extend(seq)
            before = root
            resets = streak = 0
            fast_four = False
            for tick, pad in enumerate(seq, 1):
                next(frames)
                after = rows[-1]
                if not trial and after != reference[tick-1]:
                    raise ValueError(("replay mismatch", tick))
                gain = after[0]-root[0]
                result = check(before, after)
                if gain > 256*tick:
                    result += "+average"
                large = after[0]-before[0] > 64
                if after[1] <= 255:
                    if large:
                        resets += 1
                        events["resets"] += 1
                        if streak >= 4 and 1280 <= before[1] < 2816:
                            events["possible_skid"] += 1
                    streak = 0
                else:
                    streak += 1
                    fast_four |= streak >= 4 and large
                if tick <= 15 and not fast_four:
                    events["eligible"] += 1
                    if gain > 64*tick + 192*resets:
                        result += "+count"
                counts[result] += 1
                print(trial, tick, pad[0], *after, after[0]-before[0], gain, resets, int(fast_four), result)
                before = after
            events["trials_with_fast_four"] += fast_four
            events["trials_with_reset"] += resets > 0
    print(counts, events, file=sys.stderr)
    if counts != {"ok": 273*16}:
        raise ValueError("drift assumptions failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "movie"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        sweep(args.core, path, rom, args.movie)


if __name__ == "__main__":
    main()
