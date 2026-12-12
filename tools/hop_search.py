"""Exhaust three or four frames of A, B, Left and Right at HappyLee's NTSC flagpole."""

import argparse
from collections import Counter, deque
from contextlib import closing
import csv
import ctypes as c
from dataclasses import astuple, dataclass
from itertools import islice, product
from pathlib import Path
import sys
import tempfile

from replay import read_movie, read_rom, replay


ROOT = 1283
HORIZON = 1600
# Masks in the CSV use bits 0–3 for A, B, Left and Right respectively.
KEYS = (1 << 8, 1 << 0, 1 << 6, 1 << 7)
PADS = tuple(sum(key for bit, key in enumerate(KEYS) if mask & (1 << bit))
             for mask in range(16))


@dataclass(frozen=True)
class Observation:
    engine: int
    task: int
    moving: int
    absolute: int
    running: int
    fraction: int
    x: int
    y: int

    @classmethod
    def read(cls, ram):
        return cls(
            ram[0x000E], ram[0x0746], ram[0x0045], ram[0x0700],
            ram[0x0703], ram[0x0400], ram[0x006D] * 256 + ram[0x0086], ram[0x00CE],
        )


def state_api(path):
    core = c.CDLL(str(path.resolve()))
    core.retro_serialize_size.argtypes = []
    core.retro_serialize_size.restype = c.c_size_t
    for method in (core.retro_serialize, core.retro_unserialize):
        method.argtypes = [c.c_void_p, c.c_size_t]
        method.restype = c.c_bool
    return core


def branch(samples, pending, masks, tail, observe):
    pending.extend((PADS[mask], 0) for mask in masks)
    first_pole = None
    for frame in range(ROOT + 1, ROOT + len(masks) + 1):
        next(samples)
        current = observe()
        if first_pole is None and current.engine in (4, 5):
            first_pole = frame, current
    if first_pole is None:
        return None, current, None
    grab, sample = first_pole
    if sample.engine != 5:
        return grab, sample, None

    if current.task == 2:
        raise ValueError("star-flag task 2 occurred before the end of the hop window")
    pending.extend(tail)
    for frame in range(ROOT + len(masks) + 1, HORIZON + 1):
        next(samples)
        if observe().task == 2:
            pending.clear()
            return grab, sample, frame
    return grab, sample, None


def search(core_path, rom_path, rom, movie, writer, length):
    core = state_api(core_path)
    prefix = movie[:ROOT]
    reference = tuple(
        PADS.index(left) if right == 0 else -1
        for left, right in movie[ROOT:ROOT + length]
    )
    if len(reference) != length or -1 in reference:
        raise ValueError("reference hop is outside the four-button search alphabet")
    tail = movie[ROOT + length:HORIZON]

    ram = None

    def capture(_, view):
        nonlocal ram
        ram = view

    def observe():
        return Observation.read(ram)

    def consume_prefix(samples):
        for _ in islice(samples, ROOT):
            pass
        if (observe().engine, observe().x, observe().y) != (8, 3158, 176):
            raise ValueError("reference alignment failed at the hop root")

    # First get a calibration without invoking save states at all.
    with closing(replay(core_path, rom_path, rom, movie[:HORIZON], after_frame=capture)) as fresh:
        consume_prefix(fresh)
        fresh_grab = None
        for frame, _ in enumerate(fresh, start=ROOT + 1):
            sample = observe()
            if fresh_grab is None and sample.engine in (4, 5):
                fresh_grab = frame, sample
            if sample.task == 2:
                fresh_trial = *fresh_grab, frame
                break
        else:
            raise ValueError("reference movie did not reach star-flag task 2")
    if (fresh_trial[0], fresh_trial[1], fresh_trial[2]) != (
        1286, Observation(5, 0, 2, 1, 40, 80, 3161, 164), 1412,
    ):
        raise ValueError(f"unexpected reference hop {fresh_trial}")

    pending = deque(prefix)

    def scheduled_frames():
        while pending:
            yield pending.popleft()

    counts = Counter()
    durations = Counter()
    with closing(replay(core_path, rom_path, rom, scheduled_frames(),
                        after_frame=capture)) as samples:
        consume_prefix(samples)
        state_size = core.retro_serialize_size()
        if not state_size:
            raise ValueError("core did not provide a save-state size")
        state = c.create_string_buffer(state_size)
        if not core.retro_serialize(state, state_size):
            raise ValueError("could not save hop root")
        root_ram = bytes(ram)

        def restore():
            if not core.retro_unserialize(state, state_size) or bytes(ram) != root_ram:
                raise ValueError("could not restore hop root")

        # Exercise a state round trip before the search and again after all branches.
        for masks in (reference, *product(range(16), repeat=length), reference):
            restore()
            index = counts["trials"]
            grab, sample, task2 = trial = branch(samples, pending, masks, tail, observe)
            is_check = index == 0 or index == 16**length + 1
            if is_check or masks == reference:
                if trial != fresh_trial:
                    raise ValueError(f"restored reference diverged at trial {index}: {trial}")
            counts["trials"] += 1
            if is_check:
                continue
            duration = None if task2 is None else task2 - grab
            kind = "miss" if grab is None else ("immediate" if sample.engine == 5 else "slide")
            counts[kind] += 1
            if kind == "immediate":
                durations[duration] += 1
            writer.writerow((*masks, int(masks == reference), kind, grab,
                             *astuple(sample), task2, duration))
    return reference, counts, durations


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", type=Path, required=True)
    parser.add_argument("--rom", type=Path, required=True)
    parser.add_argument("--movie", type=Path, required=True)
    parser.add_argument("--length", type=int, choices=(3, 4), default=3)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    inputs = read_movie(args.movie, rom)
    if len(inputs) < HORIZON + 2 or any(left or right for left, right in inputs[:2]):
        parser.error("expected a full movie starting with two neutral rows")
    writer = csv.writer(sys.stdout, lineterminator="\n")
    columns = [f"mask_{ROOT + k + 1}" for k in range(args.length)]
    writer.writerow((*columns, "reference", "outcome", "grab_frame",
                     *Observation.__dataclass_fields__, "task2_frame", "grab_to_task2"))
    try:
        with tempfile.TemporaryDirectory(prefix="smb-hop-search-") as directory:
            path = Path(directory) / "game.nes"
            path.write_bytes(rom)
            reference, counts, durations = search(args.core, path, rom, inputs[2:], writer, args.length)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
    print(f"reference masks {reference}, counts {dict(counts)}, "
          f"immediate grab-to-task2 histogram {dict(durations)}", file=sys.stderr)


if __name__ == "__main__":
    main()
