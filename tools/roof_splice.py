"""Reproduce the 475-update warp room from a power-on HappyLee FM2."""

import argparse
import hashlib
from pathlib import Path
from tempfile import TemporaryDirectory
from uuid import NAMESPACE_URL, uuid5

from check_roof import check, project
from replay import BUTTON_IDS, read_movie, read_rom, replay

SOURCE = "66f28af696f95f642ae962829d51a4d7071ee3255cf39b277c84c6f3ff6e191b"
START = 7245
RIGHT, LEFT, A, RUN = 128, 64, 256, 129
# First occurrences of (world, stage, mode, task, engine) in RAM.
# Warp legs start at the intro load. Other legs start at first control.
SPLITS = {
    (0, 1, 1, 0, 5): 1942,
    (3, 0, 1, 3, 8): 3979,
    (3, 1, 1, 0, 5): 6040,
    (7, 0, 1, 3, 8): 7931,
    (7, 1, 1, 3, 8): 10977,
    (7, 2, 1, 3, 8): 13120,
    (7, 3, 1, 3, 8): 15221,
    (7, 3, 2, 0, 8): 17865,
}


def roof(pads):
    result = pads.copy()
    for tick in [*range(292, 296), *range(306, 322)]:
        j = START + tick - 1
        result[j] = (result[j][0] | RIGHT, 0)
    # Replace 29 frames by 28. Resume at the original landing + 1.
    result[START+395:START+424] = [(LEFT, 0)] * 25 + [(0, 0)] * 3
    return result


def delay(pads):
    """Spend the saved tick before the first pipe to preserve 8-1 parity."""
    result = pads.copy()
    result.insert(7031, (RIGHT, 0))
    for j in range(7099, 7101):
        result[j] = (result[j][0] | RIGHT, 0)
    result[7124:7128] = [(RIGHT | A, 0)] + [(A, 0)] * 3
    return result


def eight(pads):
    """Keep the earlier warp and adapt 8-1 to the changed collision timing."""
    result = pads.copy()

    def put(first, last, buttons, *, add=False):
        for tick in range(first, last+1):
            j = START + tick - 1
            result[j] = (buttons | (result[j][0] if add else 0), 0)

    for first, last in [(790, 792), (797, 857), (1488, 1550), (2697, 2710)]:
        put(first, last, RUN, add=True)
    put(1151, 1243, RUN)
    put(1190, 1199, 0)
    put(1486, 1486, RUN)
    put(1566, 1567, 0)
    put(1580, 1645, RUN)
    put(1643, 1644, 0)
    put(1646, 1646, LEFT)
    put(2633, 2672, RUN)
    for first, last in [(1152, 1163), (1170, 1179), (1580, 1592), (2633, 2640)]:
        put(first, last, A, add=True)
    for first, last in [(1451, 1460), (2144, 2164), (2265, 2265), (2308, 2322),
                        (2400, 2413), (2824, 2832), (2875, 2875)]:
        put(first, last, A)
    put(2833, 2833, 0)
    put(2874, 2874, LEFT)
    return result


def write_movie(source, output, pads):
    def controller(mask):
        return "".join(c if mask & (1 << b) else "."
                       for c, b in zip("RLDUTSBA", BUTTON_IDS, strict=True))

    header = source.read_text().split("|", 1)[0].splitlines()
    with output.open("x") as out:
        for line in header:
            if line.startswith("guid "):
                line = f"guid {uuid5(NAMESPACE_URL, SOURCE + repr(pads))}"
            elif line.startswith("comment author "):
                line = "comment Based on HappyLee with a 475-tick warp room"
            elif line.startswith("rerecordCount "):
                line = "rerecordCount 0"
            print(line, file=out)
        for i, (p, q) in enumerate([(0, 0)]*2 + pads):
            print(f"|{int(i == 0)}|{controller(p)}|{controller(q)}||", file=out)


def run(core, path, rom, label, pads, start, expected, phase, axe, main_rows=None):
    rows = []
    events = {}
    boundaries = {}

    def capture(frame, r):
        boundary = (r[0x75f], r[0x75c], r[0x770], r[0x772], r[14])
        if boundary in SPLITS:
            boundaries.setdefault(boundary, frame)
        if main_rows is not None and 6582 <= frame <= 7170:
            x = (256*r[0x6d]+r[0x86])*256+r[0x400]
            v = ((r[0x57]+128) % 256-128)*256+r[0x705]
            main_rows.append((frame-6582, x, v, r[0x33], r[0x45], r[0x703],
                              r[0x783], r[0x6fc], 256*r[0x71a]+r[0x71c]))
        if start <= frame <= start+476:
            rows.append(project(r))
        if r[0x75f] == 3 and r[14] == 3 and frame > 6582:
            events.setdefault("main", frame)
        if r[0x75f] == 7 and r[0x772] == 3 and r[14] == 8:
            events.setdefault("play", (frame, r[9]))
        if r[0x770] == 2:
            events.setdefault("axe", frame)

    for _ in replay(core, path, rom, pads + [(0, 0)]*180, after_frame=capture):
        pass
    result = check(rows)
    print(label, result, events)
    target = {"main": start-75, "play": (7931, phase)}
    if axe:
        target["axe"] = 17865
        if boundaries != SPLITS:
            raise ValueError((label, "split mismatch", boundaries))
        print(label, "boundaries", *(boundaries[k] for k in SPLITS))
    if result != expected or events != target:
        raise ValueError((label, expected, target))
    return rows[:476]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("core", "rom", "movie", "trace"):
        parser.add_argument(arg, type=Path)
    parser.add_argument("--output-dir", type=Path, help="save both verified FM2 variants")
    parser.add_argument("--main-trace", type=Path, help="save the main room from the revised 8-1 run")
    args = parser.parse_args()
    main_rows = []
    rom = read_rom(args.rom)
    if hashlib.sha256(args.movie.read_bytes()).hexdigest() != SOURCE:
        raise ValueError("expected HappyLee's reference FM2")
    pads = read_movie(args.movie, rom)[2:]
    short = roof(pads)
    direct = short.copy()
    direct.insert(START+475, (0, 0))
    original = ("exit", 396, 476, 2464, 244992, 0, 207488)
    best = ("exit", 395, 475, 2976, 245248, 0, 208048)
    with TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        run(args.core, path, rom, "original", pads, START, original, 160, True)
        rows = run(args.core, path, rom, "unrepaired", direct, START, best, 161, False)
        for name, variant, shift in [("delay", delay(short), 1), ("eight", eight(direct), 0)]:
            movie = Path(directory) / f"roof-{name}.fm2"
            write_movie(args.movie, movie, variant)
            parsed = read_movie(movie, rom)[2:]
            if parsed != variant or len(parsed) != len(pads):
                raise ValueError("FM2 round trip")
            observed = run(args.core, path, rom, name, parsed, START+shift, best, 161-shift, True,
                           main_rows if name == "eight" else None)
            if observed != rows:
                raise ValueError("roof replay divergence")
            if args.output_dir:
                with (args.output_dir / movie.name).open("xb") as output:
                    output.write(movie.read_bytes())
    if args.main_trace:
        if len(main_rows) != 589:
            raise ValueError("incomplete 4-2 main room")
        with args.main_trace.open("x") as output:
            for row in main_rows:
                print(*row, file=output)
    with args.trace.open("x") as output:
        air = False
        for i, (x, v, _, _, face, state) in enumerate(rows):
            kind = "right" if face == 1 else "jump" if air or state else "other"
            print(i, x, v, kind, file=output)
            air = bool(state)


if __name__ == "__main__":
    main()
