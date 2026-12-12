"""Sample parser timing and camera correction in the last stages of Worlds 5–7."""

import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile

from check_warp import check_meter, sample
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay


MOVIE_DIGEST = "a9a3403b639cd30bd06d721ebb44449555ac64f979d95b3ce1c77642bc4ba423"
DELAYS = (0, 1, 7, 21)
HORIZON = 1800
# Reserve two pixels of the pair's allowance for the initial fractions.
CREDIT = 254 * 256
# World, level, first control, area, marker column, tile row, tile byte.
STAGES = (
    (5, 3, 36924, 0x26, 152, 1, 0x25),
    (5, 4, 38584, 0x62, 141, 6, 0xC5),
    (6, 3, 44320, 0x2D, 167, 1, 0x25),
    (6, 4, 46085, 0x60, 141, 6, 0xC5),
    (7, 3, 53104, 0x27, 225, 1, 0x25),
    (7, 4, 55142, 0x64, 205, 6, 0xC5),
)


def check_snapshot(previous, current):
    """A video frame may end after a batch debit but before its first task."""
    edge, rem, column, task = current[:4]
    if previous[3] == 0 and task == 8:
        old, credit, old_column, _ = previous[:4]
        balance = (credit + edge - old) % 256
        if edge < old or column != old_column or not 32 <= balance < 160 or rem != balance - 32:
            raise ValueError("incomplete batch accounting")
        return "batch"
    return check_meter(previous, current)


def run_stage(core, path, rom, pads, stage, delay, trace):
    world, level, start, area, goal, row, tile = stage
    tile_address = 0x500 + goal // 16 % 2 * 208 + row * 16 + goal % 16
    fraction = initial_fraction = extra = 0
    split_batches = 0
    previous = None
    outcome = None

    def capture(frame, ram):
        nonlocal previous, outcome, fraction, initial_fraction, extra, split_batches
        if frame < start:
            return
        current = sample(ram)
        edge, _, column, _ = current[:4]
        current_fraction = ram[0x400]
        ticks = frame - start
        if frame == start:
            actual = (ram[0x75F] + 1, ram[0x75C] + 1, ram[0x750], ram[0x772], ram[14])
            if actual != (world, level, area, 3, 8) or current[:4] != (0, 0, 24, 0):
                outcome = ("alignment failure", ticks, edge, column, (actual, current))
            initial_fraction = current_fraction
        else:
            try:
                event = check_snapshot(previous, current)
                split_batches += int(event == "batch")
                extra += max(0, 256 * (edge - previous[0]) + current_fraction - fraction - 640)
                if edge * 256 + current_fraction - initial_fraction > ticks * 640 + extra:
                    raise ValueError("camera correction does not cover net displacement")
                if ram[14] in (6, 11) or ram[0xB5] >= 2:
                    outcome = ("death", ticks, edge, column, (ram[14], ram[0xB5]))
                elif ram[0x772] != 3 or (ram[0x75F] + 1, ram[0x75C] + 1) != (world, level):
                    outcome = ("interrupted", ticks, edge, column, (ram[0x772], ram[14]))
                elif event == "core" and column == goal:
                    if ram[tile_address] != tile or 32 * (column // 2 + 1) > edge + 384:
                        raise ValueError(("finish marker", current, ram[tile_address]))
                    outcome = ("marker", ticks, edge, column, ())
            except ValueError as error:
                outcome = ("meter failure", ticks, edge, column, (error.args, previous, current))
        fraction = current_fraction
        previous = current
        print(ticks, *current[:4], current_fraction, extra, file=trace)

    inputs = pads[:start] + [(0, 0)] * delay + pads[start:start + HORIZON]
    for _ in replay(core, path, rom, inputs, after_frame=capture):
        if outcome is not None:
            break
    if outcome is None:
        outcome = ("timeout", HORIZON + delay, previous[0], previous[2], ())
    name, ticks, edge, column, detail = outcome
    print(f"{world}-{level} {delay} {name!r} {ticks} {edge} {column} {extra} "
          f"{split_batches} {detail!r}",
          flush=True)
    return name, extra, ticks


def check_steps(rows, runs, expected):
    checker = Path(__file__).with_name("late-traces.lean")
    check = subprocess.run(["nice", "ionice", "-c", "3", "lake", "env", "lean",
                            "--run", str(checker), str(rows)],
                           check=True, stdout=subprocess.PIPE, text=True)
    if check.stdout.strip() != f"{runs} runs, {expected} checked steps":
        raise ValueError(("incomplete Lean check", check.stdout))
    return check.stdout.strip()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("core", type=Path)
    parser.add_argument("warpless", type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    if hashlib.sha256(args.warpless.read_bytes()).hexdigest() != MOVIE_DIGEST:
        parser.error("expected TASVideos movie 3728M")
    pads = read_movie(args.warpless, rom)[2:]
    if len(pads) < STAGES[-1][2] + HORIZON:
        parser.error("movie truncated before the end of the sample window")
    results = {}
    print("stage delay outcome ticks camera column credit_subpixels split_batches detail", flush=True)
    with tempfile.TemporaryDirectory(prefix="smb-late-samples-") as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        rows = Path(directory) / "snapshots.txt"
        with rows.open("w") as trace:
            for stage in STAGES:
                for delay in DELAYS:
                    results[(*stage[:2], delay)] = run_stage(
                        args.core, path, rom, pads, stage, delay, trace)
        print(check_steps(rows, len(results), sum(entry[2] for entry in results.values())))

    print("world delay complete_pair credit_subpixels limit_subpixels")
    over = False
    for world in (5, 6, 7):
        for delay in DELAYS:
            pair = [results[(world, level, delay)] for level in (3, 4)]
            complete = all(name == "marker" for name, _, _ in pair)
            credit = sum(extra for _, extra, _ in pair)
            print(world, delay, complete, credit, CREDIT)
            over |= credit > CREDIT
        maximum = sum(max(results[(world, level, delay)][1] for delay in DELAYS)
                      for level in (3, 4))
        print(f"world {world} sum of stage maxima: {maximum} / {CREDIT}")
        over |= maximum > CREDIT
    invalid = any(name.endswith("failure") or (delay == 0 and name != "marker")
                  for (_, _, delay), (name, _, _) in results.items())
    if over or invalid:
        parser.exit(1, "one or more sampled parser or credit expectations failed\n")


if __name__ == "__main__":
    main()
