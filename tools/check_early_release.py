"""Try a 17,843 last input on NTSC using only controller changes.

From HappyLee's frame 17,743, run right with B and vary the previous
A hold. Leave A up at 17,821, press A on 17,822–17,843 and then coast.
The CSV includes failed approaches. Each row shares the movie prefix.
"""

import argparse
from collections import Counter, deque
from contextlib import closing
import csv
import ctypes as c
from itertools import chain, islice
from pathlib import Path
import sys
import tempfile

from hop_search import state_api
from replay import read_movie, read_rom, replay


ROOT = 17743
LAUNCH = 17822
CHECK = 17831
LAST = 17843
END = LAST + 180


def attempt(start, hold):
    return [(129 + 256*int(start <= t < start+hold or t >= LAUNCH), 0)
            for t in range(ROOT+1, LAST+1)] + [(0, 0)]*(END-LAST)


def observe(frames, ram):
    """Read the live emulator view after each update, including the death tick."""
    row = {}
    death = axe = None
    for t in range(ROOT+1, END+1):
        next(frames)
        if ram[14] == 11 and death is None:
            death = t
        if ram[0x770] == 2 and axe is None:
            axe = t
        if t == LAUNCH-1:
            row.update(pre_engine=ram[14], pre_state=ram[29], pre_y=ram[206],
                       pre_x=256*ram[109]+ram[134], pre_speed=ram[87])
        if t == LAUNCH:
            row.update(jump_state=ram[29], jump_y=ram[206], jump_v=ram[159])
        if t == CHECK-1:
            row.update(prior_engine=ram[14], prior_counter=ram[9], prior_collision=ram[0x492],
                       prior_status=ram[0x756], prior_size=ram[0x754])
        if t == CHECK:
            row.update(engine=ram[14], state=ram[29], x=256*ram[109]+ram[134],
                       x_frac=ram[0x400], y=ram[206], y_frac=ram[0x416],
                       counter=ram[9], left=256*ram[0x71a]+ram[0x71c],
                       injury=ram[0x79e], star=ram[0x79f], player_high=ram[0xb5],
                       player_offscreen=ram[0x3d0], player_shape=ram[0x499],
                       enemy_shape=ram[0x49b],
                       enemy_live=ram[16], enemy_id=ram[23], enemy_state=ram[31],
                       enemy_x=256*ram[111]+ram[136], enemy_y=ram[208],
                       enemy_collision=ram[0x492], enemy_offscreen=ram[0x3d9],
                       player_box=bytes(ram[0x4ac:0x4b0]).hex(),
                       enemy_box=bytes(ram[0x4b4:0x4b8]).hex())
    launch = (row["pre_engine"], row["pre_state"], row["pre_y"],
              row["jump_state"], row["jump_y"]) == (8, 0, 128, 1, 123)
    fast = launch and row["x"] >= 4719 and row["y"] == 85
    row.update(launch=launch, fast=fast, death=death, axe=axe)
    return row


def search(core_path, path, rom, happy, n1):
    core = state_api(core_path)
    ram = None

    def capture(_, view):
        nonlocal ram
        ram = view

    def fresh(pads):
        with closing(replay(core_path, path, rom, pads, after_frame=capture)) as frames:
            for _ in islice(frames, ROOT):
                pass
            return observe(frames, ram)

    controls = {}
    for name, movie, last, axe in (("happy", happy, 17847, 17865), ("n1", n1, 17844, 17866)):
        if max(t for t, p in enumerate(movie, 1) if p != (0, 0)) != last:
            raise ValueError(("alignment", name))
        for stop in (last, last-1):
            pads = movie[:stop] + [(0, 0)]*(END-stop)
            result = fresh(pads)
            if result["axe"] != (axe if stop == last else None):
                raise ValueError(("control", name, stop, result))
            print(name, stop, result, file=sys.stderr)
            if name == "happy":
                controls[stop] = pads[ROOT:], result

    pending = deque(happy[:ROOT])

    def schedule():
        while pending:
            yield pending.popleft()

    counts = Counter()
    fast_rows = []
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, ROOT):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        root = bytes(ram)
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")

        def run(tail):
            if pending or not core.retro_unserialize(saved, size) or bytes(ram) != root:
                raise ValueError("restore failed")
            pending.extend(tail)
            return observe(frames, ram)

        def calibrate():
            for tail, expected in controls.values():
                if run(tail) != expected:
                    raise ValueError("restored control diverged")

        calibrate()
        writer = csv.DictWriter(sys.stdout, ["start", "hold", *controls[17847][1]], lineterminator="\n")
        writer.writeheader()
        jumps = ((t, n) for t in range(ROOT+1, LAUNCH-1)
                 for n in range(1, min(35, LAUNCH-1-t)+1))
        for start, hold in chain([(0, 0)], jumps):
            row = run(attempt(start, hold))
            writer.writerow(dict(start=start, hold=hold, **row))
            counts["attempts"] += 1
            counts["launches"] += row["launch"]
            counts["fast"] += row["fast"]
            counts["axe"] += row["axe"] is not None
            if row["fast"]:
                counts["critical_deaths"] += row["death"] == CHECK
                fast_rows.append((start, hold, row))
        calibrate()

    print(dict(counts), file=sys.stderr)
    # Regression expectations from the initial controller sweep. Report
    # any deviation only after retaining the entire search in the CSV.
    if counts != Counter(attempts=2101, launches=671, fast=671, critical_deaths=671, axe=0):
        raise ValueError(("changed early release outcomes", counts))
    for start, hold, row in (fast_rows[0], fast_rows[-1]):
        if fresh(happy[:ROOT]+attempt(start, hold)) != row:
            raise ValueError(("power-on mismatch", start, hold))
        print("confirmed", start, hold, row, file=sys.stderr)
    ref = fast_rows[0][2]
    if any(row != ref for _, _, row in fast_rows):
        raise ValueError("fast approach observations diverged")
    if (ref["prior_status"], ref["prior_size"], ref["player_shape"], ref["enemy_shape"],
            ref["player_high"], ref["player_offscreen"], ref["enemy_offscreen"],
            ref["injury"], ref["star"], ref["enemy_state"], ref["prior_counter"],
            ref["counter"]) != (0, 1, 1, 10, 1, 0, 0, 0, 0, 0, 107, 108):
        raise ValueError(("changed collision gates", ref))
    if (ref["prior_engine"], ref["prior_collision"], ref["engine"], ref["enemy_collision"],
            ref["enemy_live"], ref["enemy_id"], ref["enemy_x"], ref["enemy_y"],
            ref["player_box"], ref["enemy_box"]) != (8, 0, 11, 1, 1, 45, 4728, 95, "87699175", "8c619c74"):
        raise ValueError(("changed collision", ref))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "n1"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        search(args.core, path, rom, read_movie(args.happy, rom)[2:], read_movie(args.n1, rom)[2:])


if __name__ == "__main__":
    main()
