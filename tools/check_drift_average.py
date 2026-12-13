"""Check 4-2 BurstStep and prefix bounds in QuickNES after a wall hit."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice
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
    w = max(v, 0) + acceleration(v, face, new_face)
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
    queue = deque(pads[:6790])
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
    rng = random.Random(420016)
    counts = Counter()
    print("trial tick pad x v face timer dx gain result")
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for frame, _ in enumerate(islice(frames, 6790), 1):
            if rows and rows[-1][3] == 16 and rows[-1][1] <= 255:
                break
        root = rows[-1]
        if rows[0][0]//256 != 466 or root[3] != 16 or root[1] > 255:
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
            for tick, pad in enumerate(seq, 1):
                next(frames)
                after = rows[-1]
                if not trial and after != reference[tick-1]:
                    raise ValueError(("replay mismatch", tick))
                gain = after[0]-root[0]
                result = check(before, after)
                if gain > 256*tick:
                    result += "+average"
                counts[result] += 1
                print(trial, tick, pad[0], *after, after[0]-before[0], gain, result)
                before = after
    print(counts, file=sys.stderr)
    if counts != {"ok": 273*16}:
        raise ValueError("drift assumptions failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        sweep(args.core, path, rom, args.maru)


if __name__ == "__main__":
    main()
