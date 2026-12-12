"""Check the 1-2 turnaround projection on NTSC QuickNES."""

import argparse
from collections import Counter
from pathlib import Path
import random
import sys
import tempfile

from hop_search import PADS
from replay import read_movie, read_rom, replay

CONTROL, START, END = 2484, 1160, 1340


def project(r):
    pixel = 256*r[0x6d] + r[0x86]
    x = 256*pixel + r[0x400]
    speed = 256*((r[87]+128) % 256-128) + r[0x705]
    lead = pixel - (256*r[0x71a] + r[0x71c])
    return x, speed, lead, r[14], r[0x75f]


def check(states):
    x, v, lead, task, world = zip(*states)
    n = next((i for i in range(len(x)) if task[i] == 3 and world[i] == 3), None)
    if n is None:
        return "miss", START+len(x)-1, x[-1], task[-1], world[-1]
    loss = 640*START + 512*lead[0] - x[0]
    if lead[0] < 112 or x[0] > 2800*256 or x[n] >= 2861*256:
        return "geometry", START+n, x[0], lead[0], x[n]
    peak = next((i for i in range(n) if v[i] >= 0 > v[i+1]
                 and x[i] >= (2816+lead[0])*256), None)
    if peak is None:
        return "camera", START+n, lead[0], max(x[:n])
    for i in range(n):
        speed = v[i+1]
        if (x[i+1]-x[i] != 16*(speed//256) or abs(speed//256) > 40 or
                (speed < 6144 and v[i] > max(2815, speed+456)) or
                speed < min(0, v[i])-456):
            return "motion", START+n, START+i, states[i], states[i+1]
    if START+n <= 1272 and loss >= 94784:
        raise ValueError("contradiction to Turn.threshold")
    return "exit", START+n, loss, START+peak, x[peak], x[n]


def run(core, path, rom, movie):
    original = read_movie(movie, rom)[2:CONTROL+END+2]
    counts = Counter()
    for seed in range(-1, 64):
        pads = original.copy()
        edit = ()
        if seed >= 0:
            rng = random.Random(seed)
            tick = rng.randint(1190, 1279)
            length = rng.randint(1, 5)
            mask = rng.choice(PADS)
            i = CONTROL+tick-1
            if pads[i:i+length] == [(mask, 0)]*length:
                mask ^= 128
            pads[i:i+length] = [(mask, 0)]*length
            edit = tick, length, mask
        states = []

        def record(frame, ram):
            if frame >= CONTROL+START:
                states.append(project(ram))

        for _ in replay(core, path, rom, pads, after_frame=record):
            pass
        if len(states) != END-START+1:
            raise ValueError("short replay")
        result = check(states)
        print(movie.name, seed, *edit, *result)
        counts[result[0]] += 1
        if seed == -1 and result[0] != "exit":
            raise ValueError(result)
    print(movie.name, counts, file=sys.stderr)
    return counts["exit"] + counts["miss"] == 65


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        results = [run(args.core, path, rom, m) for m in (args.happy, args.maru)]
        if not all(results):
            raise SystemExit("uncovered exits")


if __name__ == "__main__":
    main()
