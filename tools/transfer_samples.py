"""Emit QuickNES samples of both NTSC World 1-1 pipe transfers."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice
import json
from pathlib import Path
import random
import sys
import tempfile

from hop_search import state_api
from replay import read_movie, read_rom, replay


UP, DOWN, LEFT, RIGHT, A, B = 16, 32, 64, 128, 256, 1
BUTTONS = (UP, DOWN, LEFT, RIGHT, A, B)
ALL = sum(BUTTONS)
REFERENCES = (
    ("happylee", (562, 653, 916, 16, 11), (764, 1046, 196, 192, 20)),
    ("maru", (564, 655, 916, 80, 9), (766, 1048, 195, 192, 18)),
)


def x_position(ram):
    return ram[0x6D] * 256 + ram[0x86]


def local(ram):
    return (ram[0x0770], ram[0x075F], ram[0x075C]) == (1, 0, 0)


def engine(ram, value):
    return local(ram) and ram[0x0772] == 3 and ram[0x0E] == value


def observation(ram):
    signed_y_speed = (ram[0x9F] + 128) % 256 - 128
    return (
        ram[0x0772], ram[0x073C], ram[0x071E], ram[0x0E], ram[0x06DE],
        ram[0xCE], ram[0x0416], signed_y_speed * 256 + ram[0x0433],
        ram[0x077F], x_position(ram), ram[0x0400], ram[0x071A],
    )


def approaches(reference, pipe):
    down = DOWN if pipe == 3 else 0
    actions = (0, LEFT, RIGHT, LEFT | RIGHT, A, B, RIGHT | B, LEFT | B,
               A | RIGHT | B, ALL)
    for action in actions:
        for ticks in (1, 2, 4, 8, 16, 24):
            yield f"replace-{action}-{ticks}", [action | down] * ticks + reference[ticks:]
    for direction in (0, LEFT, RIGHT, LEFT | RIGHT):
        for extra in (0, B, A, A | B):
            action = direction | extra | down
            yield f"hold-{action}", [action] * len(reference)
    for delay in range(1, 9):
        yield f"delay-{delay}", [0] * delay + reference[:-delay]
    for seed in range(16):
        rng = random.Random(seed)
        masks = []
        while len(masks) < len(reference):
            mask = rng.choice((down, RIGHT | down, RIGHT | B | down, rng.randrange(512) & ALL))
            masks.extend([mask] * rng.randint(1, 8))
        yield f"seed-{seed}", masks[:len(reference)]


def during_transfer(seed, horizon):
    rng = random.Random(seed)
    masks = []
    while len(masks) < horizon:
        mask = rng.choice((0, ALL, LEFT | RIGHT, UP | DOWN, rng.randrange(512) & ALL))
        masks.extend([mask] * rng.randint(1, 12))
    return masks[:horizon]


def emit(name, trace):
    for tick, ram in enumerate(trace):
        print(name, tick, *observation(ram))


def measure(core_path, path, rom, inputs, boot, label, pipe, alignment):
    entry, returned, expected_x, expected_fraction, expected_phase = alignment
    duration = returned - entry
    horizon = duration + 32
    if (
        not engine(boot[entry - 1], 8)
        or not engine(boot[entry], pipe)
        or not engine(boot[returned], 8)
        or any(engine(boot[k], 8) for k in range(entry + 1, returned))
        or (x_position(boot[entry]), boot[entry][0x0400], boot[entry][0x077F])
        != (expected_x, expected_fraction, expected_phase)
    ):
        raise ValueError(f"{label}: fresh reference transfer does not match alignment")

    totals = Counter()
    positions = Counter()
    durations = Counter()
    phases = Counter()

    def record(name, trace, trial_entry):
        if not trace:
            return
        case = f"{label}-{name}"
        if not engine(trace[-1], 8):
            raise ValueError(f"{case}: internal error: transfer result does not end at engine 8")
        totals["successful"] += 1
        positions[(x_position(trace[0]), trace[0][0x0400])] += 1
        phases[trace[0][0x077F]] += 1
        durations[len(trace) - 1] += 1
        emit(case, trace)
        print(json.dumps({"name": case, "entry_frame": trial_entry,
                          "duration": len(trace) - 1}), file=sys.stderr)

    record("reference", boot[entry:returned + 1], entry)
    core = state_api(core_path)
    for fork in (entry, entry - 1, entry - 5, entry - 12, entry - 24):
        ram = None
        pending = deque(inputs[:fork])

        def capture(_, view):
            nonlocal ram
            ram = view

        def schedule():
            while pending:
                yield pending.popleft()

        with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as stream:
            for _ in islice(stream, fork):
                pass
            if bytes(ram) != boot[fork]:
                raise ValueError(f"{label}: fork {fork} diverged from fresh reference")
            size = core.retro_serialize_size()
            if not size:
                raise ValueError(f"{label}: core did not provide a save-state size")
            saved = c.create_string_buffer(size)
            if not core.retro_serialize(saved, size):
                raise ValueError(f"{label}: could not save fork {fork}")

            def restore():
                if not core.retro_unserialize(saved, size) or bytes(ram) != boot[fork]:
                    raise ValueError(f"{label}: could not restore fork {fork}")

            def step():
                next(stream)
                return bytes(ram)

            def transfer(masks):
                trace = [bytes(ram)]
                pending.extend((mask, 0) for mask in masks)
                for _ in masks:
                    row = step()
                    trace.append(row)
                    if engine(row, 8):
                        pending.clear()
                        return trace, None
                    if not local(row) or row[0x0E] == 11:
                        pending.clear()
                        return None, f"left transfer in engine {row[0x0E]}"
                return None, "transfer horizon"

            reference_masks = [pad for pad, _ in inputs[entry:entry + horizon]]
            if fork == entry:
                restore()
                trace, _ = transfer(reference_masks)
                if trace != boot[entry:returned + 1]:
                    raise ValueError(f"{label}: restored reference diverged")
                transfer_cases = [
                    (f"hold-{mask}", [mask] * horizon)
                    for mask in (0, LEFT, RIGHT, LEFT | RIGHT, DOWN, UP | DOWN, ALL)
                ]
                transfer_cases.extend(
                    (f"seed-{seed}", during_transfer(seed, horizon)) for seed in range(32)
                )
                for name, masks in transfer_cases:
                    restore()
                    trace, problem = transfer(masks)
                    case = f"{label}-transfer-{name}"
                    if problem:
                        totals[problem] += 1
                        print(json.dumps({"name": case, "problem": problem}), file=sys.stderr)
                    else:
                        record(f"transfer-{name}", trace, entry)
                restore()
                trace, _ = transfer(reference_masks)
                if trace != boot[entry:returned + 1]:
                    raise ValueError(f"{label}: final restored reference diverged")
                continue

            reference_approach = [pad for pad, _ in inputs[fork:entry + 48]]
            for seed, (name, masks) in enumerate(approaches(reference_approach, pipe)):
                restore()
                pending.extend((mask, 0) for mask in masks)
                trial_entry = None
                problem = "approach horizon"
                case = f"fork-{fork}-{name}"
                for frame in range(fork + 1, fork + len(masks) + 1):
                    row = step()
                    if engine(row, pipe):
                        trial_entry = frame
                        break
                    if not engine(row, 8):
                        problem = f"left approach in engine {row[0x0E]}"
                        break
                pending.clear()
                if trial_entry is not None:
                    trace, problem = transfer(during_transfer(seed, horizon))
                    if not problem:
                        record(case, trace, trial_entry)
                if problem:
                    totals[problem] += 1
                    print(json.dumps({"name": f"{label}-{case}", "problem": problem}),
                          file=sys.stderr)

    print(json.dumps({"type": "summary", "transfer": label, "counts": dict(totals),
                      "entry_positions": [[*xy, count] for xy, count in sorted(positions.items())],
                      "durations": dict(durations), "entry_phases": dict(phases)}), file=sys.stderr)
    if len(positions) < 2:
        raise ValueError(f"{label}: approach variants did not vary entry position")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("core", type=Path)
    parser.add_argument("rom", type=Path)
    parser.add_argument("happylee", type=Path)
    parser.add_argument("maru", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    try:
        with tempfile.TemporaryDirectory(prefix="smb-transfer-samples-") as directory:
            path = Path(directory) / "game.nes"
            path.write_bytes(rom)
            for label, vertical, horizontal in REFERENCES:
                movie = read_movie(getattr(args, label), rom)
                if len(movie) < horizontal[1] + 40 or any(
                    left or right for left, right in movie[:2]
                ):
                    raise ValueError(f"{label}: expected full movie with two leading neutral rows")
                inputs = movie[2:]
                if any(right for _, right in inputs[:horizontal[1] + 32]):
                    raise ValueError(f"{label}: expected neutral controller 2")
                boot = [None]

                def capture(_, ram):
                    boot.append(bytes(ram))

                for _ in replay(args.core, path, rom, inputs[:horizontal[1]], after_frame=capture):
                    pass
                transfers = (("vertical", 3, vertical), ("horizontal", 2, horizontal))
                for name, pipe, alignment in transfers:
                    measure(args.core, path, rom, inputs, boot, f"{label}-{name}", pipe, alignment)
    except ValueError as error:
        parser.exit(1, f"{error}\n")


if __name__ == "__main__":
    main()
