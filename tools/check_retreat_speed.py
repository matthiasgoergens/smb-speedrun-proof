"""Audit saved speed, jump selection and falling gravity on QuickNES 4-2 inputs."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
import hashlib
from pathlib import Path
import random
import sys
import tempfile

from check_drop50 import ROOT
from hop_search import PADS, state_api
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay


FORK = ROOT + 50
LENGTH = 150


def cases(pads, offset):
    yield -1, pads[FORK:FORK+LENGTH]
    for index in range(64):
        seed = offset + index
        rng = random.Random(seed)
        trial = []
        for _ in range(LENGTH):
            # Keep some runs near full speed. Other runs include reversals,
            # neutral coasting and opposed directions.
            mask = rng.randrange(16) if index < 32 else rng.choice((10, 10, 11, 8, 0))
            trial.append((PADS[mask], 0))
        yield seed, trial


def branches(core_path, path, rom, pads, trace, offset):
    core = state_api(core_path)
    if trace:
        enable = c.c_uint.in_dll(core, "quicknes_mask_enabled")
        count = c.c_uint.in_dll(core, "quicknes_mask_count")
        log = ((c.c_uint*8)*16384).in_dll(core, "quicknes_mask_log")
        wall = ((c.c_uint*3)*16384).in_dll(core, "quicknes_mask_wall")
    pending = deque(pads[:FORK])
    ram = None

    def capture(frame, view):
        nonlocal ram
        ram = view

    def schedule():
        while pending:
            yield pending.popleft()

    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in range(FORK):
            next(frames)
        root = bytes(ram)
        if (root[0x75f], root[0x75c], root[14]) != (3, 1, 8):
            raise ValueError("expected normal play in 4-2")
        size = core.retro_serialize_size()
        save = c.create_string_buffer(size)
        if not size or not core.retro_serialize(save, size):
            raise ValueError("save failed")
        if trace:
            enable.value = 1
        try:
            for seed, inputs in cases(pads, offset):
                if not core.retro_unserialize(save, size) or bytes(ram) != root:
                    raise ValueError("restore failed")
                pending.extend(inputs)
                for i, (pad, _) in enumerate(inputs, 50):
                    before = bytes(ram)
                    if trace:
                        count.value = 0
                    next(frames)
                    marks = []
                    if trace:
                        if not 0 < count.value <= len(log):
                            raise ValueError(("trace overflow", seed, i, count.value))
                        for k in range(count.value):
                            pc = log[k][0]
                            if pc in (0xb450, 0xb51c, 0xb5cc, 0xbf09, 0xbf59, 0xdf4b):
                                marks.append((pc, log[k][4], wall[k][2]))
                    yield seed, i, pad, before, bytes(ram), marks
        finally:
            if trace:
                enable.value = 0


def position(m):
    return (m[0x6d]*256 + m[0x86])*256 + m[0x400]


def run(args, path, rom):
    pads = read_movie(args.movie, rom)[2:]
    reference = [row[:5] for row in branches(args.stock, path, rom, pads, False, args.seed_start)]
    if len(reference) != 65*LENGTH:
        raise ValueError("incomplete reference")
    counts = Counter()
    failures = []
    print("seed index pad dx cache0 cache1 speed raw_cache rate0 rate1 gravity state0 state1 "
          "select friction move integrate wall checks")
    for ref, row in zip(reference, branches(args.trace, path, rom, pads, True, args.seed_start), strict=True):
        seed, i, pad, before, after, marks = row
        if ref != row[:5]:
            raise ValueError(("instrumentation changed RAM", seed, i))
        hits = Counter(pc for pc, _, _ in marks)
        jump = [(v, m) for pc, v, m in marks if pc == 0xb450]
        move = [(v, m) for pc, v, m in marks if pc == 0xbf09]
        dx = position(after)-position(before)
        flags = []
        speed, saved = -1, -1
        if len(move) == 1 and len(jump) == 1 and hits[0xb51c] == 1:
            speed, saved = move[0]
            speed = (speed+128) % 256-128
            if jump[0][1] != before[0x700] or saved != after[0x700]:
                flags.append("cache-link")
            if hits[0xb5cc]:
                counts["refresh"] += 1
                if saved != abs(speed):
                    flags.append("refresh")
            else:
                counts["coast"] += 1
                if saved != before[0x700]:
                    flags.append("coast")
                if saved != abs(speed):
                    counts["stale"] += 1
            if dx > 16*speed:
                counts["forward-correction"] += 1
                if hits[0xdf4b] != 1 or speed > 0 or dx != 16*speed + 256:
                    flags.append("forward")
            elif dx >= 432:
                counts["fast"] += 1
                if saved < 27 and (hits[0xb5cc] or saved != before[0x700]):
                    flags.append("fast")
            if before[0x1d] == 0 and after[0x1d] == 1 and hits[0xbf59]:
                magnitude = jump[0][1]
                expected = 112 if magnitude < 16 else 96 if magnitude < 25 else 144
                counts[f"jump-{expected}"] += 1
                if after[0x70a] != expected:
                    flags.append("selector")
            if before[0x1d] in (1, 2) and hits[0xbf59]:
                counts["air"] += 1
                if before[0x70a] != after[0x70a]:
                    flags.append("rate-link")
                if before[0x9f] < 128:
                    counts["fall"] += 1
                    if after[0x709] != before[0x70a]:
                        flags.append("gravity")
        else:
            counts["outside"] += 1
        if flags:
            failures.append((seed, i, flags))
        print(seed, i, pad, dx, before[0x700], after[0x700], speed, saved,
              before[0x70a], after[0x70a], after[0x709], before[0x1d], after[0x1d],
              hits[0xb450], hits[0xb5cc], hits[0xbf09], hits[0xbf59], hits[0xdf4b],
              ",".join(flags) or "-")
    print(dict(counts), file=sys.stderr)
    if failures:
        raise ValueError(("mismatches", len(failures), failures[:10]))
    if not all(counts[k] for k in ("refresh", "coast", "fast", "jump-144", "fall")):
        raise ValueError("missing calibration cases")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "trace", "rom", "movie"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--seed-start", type=int, default=0)
    args = parser.parse_args()
    if args.seed_start < 0:
        parser.error("expected non-negative starting seed")
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC PRG")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory)/"game.nes"
        path.write_bytes(rom)
        run(args, path, rom)


if __name__ == "__main__":
    main()
