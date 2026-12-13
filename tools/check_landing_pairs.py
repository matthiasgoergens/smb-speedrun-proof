"""Branch two controller updates around each NTSC 4-2 landing in QuickNES."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
import csv
import hashlib
from itertools import product
from pathlib import Path
import sys
import tempfile

from check_ground_trace import ROOT
from check_landing_resets import state
from hop_search import PADS, state_api
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay


END = 18 + 21


def sample(ram):
    x, vx, y, vy, mode = state(ram)
    camera = 256*ram[0x71a]+ram[0x71c]
    return x, vx, y, vy, mode, camera, x//256-camera, ram[14]


def experiment(core_path, path, rom, pads, write):
    core = state_api(core_path)
    ram = None

    def capture(_, memory):
        nonlocal ram
        ram = memory

    # Independent power-on control for every tick after the branch.
    with closing(replay(core_path, path, rom, pads[:ROOT+END], after_frame=capture)) as frames:
        baseline = {n-ROOT: sample(ram) for n, _ in enumerate(frames, 1) if n >= ROOT}
    if (baseline[6][0], baseline[7][0], baseline[10][0], baseline[11][0]) != (
            121184, 120928, 121696, 121440):
        raise ValueError("unexpected movie or timing at the two landings")
    ahead = {}
    for landing in (7, 11):
        ahead[landing] = []
        split = ROOT+landing-1
        pending = deque(pads[:split])

        def scheduled():
            while pending:
                yield pending.popleft()

        with closing(replay(core_path, path, rom, scheduled(), after_frame=capture)) as frames:
            for _ in range(split):
                next(frames)
            size = core.retro_serialize_size()
            saved = c.create_string_buffer(size)
            initial = bytes(ram)
            if not size or not core.retro_serialize(saved, size):
                raise ValueError("cannot save landing")
            counts = Counter()
            control = tuple(p for p, _ in pads[split:split+2])
            for index, pair in enumerate((control, *product(PADS, repeat=2), control)):
                if not core.retro_unserialize(saved, size) or bytes(ram) != initial:
                    raise ValueError("landing restore mismatch")
                pending.extend((p, 0) for p in pair)
                pending.extend(pads[split+2:ROOT+END])
                branch = {}
                for tick in range(landing, END+1):
                    next(frames)
                    row = branch[tick] = sample(ram)
                    if pair == control and row != baseline[tick]:
                        raise ValueError(("control mismatch", landing, tick, row, baseline[tick]))
                    write((landing, index, *pair, tick, *row))
                if index in (0, 257):
                    continue
                landed, following = branch[landing], branch[landing+1]
                negative = landed[4] == 0 and landed[1] < 0
                counts["leftward"] += negative
                counts["leftward_then_large"] += negative and following[0]-landed[0] > 64 and following[1] <= 0
                if row[0] > baseline[END][0]:
                    ahead[landing].append(pair)
                    counts["ahead"] += 1
                counts["greater_lead"] += row[6] > baseline[END][6]
                counts["both"] += row[0] > baseline[END][0] and row[6] > baseline[END][6]
                counts["trials"] += 1
            print(landing, baseline[END], dict(counts), file=sys.stderr)
    return ahead


def edited(pads, first, second):
    trial = list(pads)
    for tick, pair in ((7, first), (11, second)):
        if pair is not None:
            start = ROOT+tick-1
            trial[start:start+2] = [(p, 0) for p in pair]
    return trial


def follow(core_path, path, rom, pads, ahead, write):
    core = state_api(core_path)
    split = ROOT+6
    pending = deque(pads[:split])
    ram = None

    def scheduled():
        while pending:
            yield pending.popleft()

    def capture(_, memory):
        nonlocal ram
        ram = memory

    with closing(replay(core_path, path, rom, scheduled(), after_frame=capture)) as frames:
        for _ in range(split):
            next(frames)
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        initial = bytes(ram)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("cannot save pipe search")
        counts = Counter()
        for first, second in product([None, *ahead[7]], [None, *ahead[11]]):
            if not core.retro_unserialize(saved, size) or bytes(ram) != initial:
                raise ValueError("pipe restore mismatch")
            trial = edited(pads, first, second)
            pending.extend(trial[split:7190])
            pipe = None
            for frame in range(split+1, 7191):
                next(frames)
                if frame == ROOT+END:
                    x, _, _, _, _, _, lead, _ = sample(ram)
                if pipe is None and ram[0x75f] == 3 and ram[14] == 3:
                    pipe = frame
                    entry = sample(ram)
            counts[pipe, x, lead] += 1
            write((*(first or (-1, -1)), *(second or (-1, -1)), x, lead, pipe,
                   *(entry if pipe else (None,)*8)))
        print("pipe", dict(counts), file=sys.stderr)

    # Replay the first improving pair in enumeration order, alone and
    # together, from power-on to the end with the unmodified suffix.
    for first, second in product([None, *ahead[7][:1]], [None, *ahead[11][:1]]):
        trial = edited(pads, first, second)
        events = {}

        def record(frame, memory):
            if frame == ROOT+END:
                events["x"] = sample(memory)[0]
            if frame > 6582 and memory[0x75f] == 3 and memory[14] == 3:
                events.setdefault("pipe", frame)
            if memory[0x770] == 2:
                events.setdefault("axe", frame)

        for _ in replay(core_path, path, rom, trial+[(0, 0)]*180, after_frame=record):
            pass
        print("power-on", first, second, events, file=sys.stderr)
        if first is None and second is None and events.get("axe") != 17865:
            raise ValueError(("axe control", events))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "movie"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--follow", type=Path, help="write pipe outcomes and run power-on controls")
    args = parser.parse_args()
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    pads = read_movie(args.movie, rom)[2:]
    writer = csv.writer(sys.stdout, lineterminator="\n")
    writer.writerow("landing index pad1 pad2 tick x vx y vy mode camera lead engine".split())
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        ahead = experiment(args.core, path, rom, pads, writer.writerow)
        if args.follow:
            with args.follow.open("w", newline="") as output:
                pipe = csv.writer(output, lineterminator="\n")
                pipe.writerow(("first1 first2 second1 second2 recovered_x recovered_lead frame "
                               "x vx y vy mode camera lead engine").split())
                follow(args.core, path, rom, pads, ahead, pipe.writerow)


if __name__ == "__main__":
    main()
