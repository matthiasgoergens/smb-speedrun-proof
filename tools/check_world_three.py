"""Certify World 3 finish markers and check the parser on warpless inputs."""

import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile

from check_warp import check_meter, sample
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay


# Level, first control, area, finish column, marker row and tile.
STAGES = [(2, 19210, 53, 209, 1, 0x25), (3, 21227, 32, 151, 1, 0x25),
          (4, 22887, 99, 141, 6, 0xc5)]


def generate(prg):
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")

    def stream(address, size, stop):
        data = prg[address-0x8000:address-0x8000+size]
        if len(data) != size or data[-1] != stop:
            raise ValueError(("stream", address))
        return list(data)

    template = Path(__file__).with_name("world-three.lean.in").read_text()
    return template.format(
        pageCode=list(prg[0x1511:0x1595]),
        guard=list(prg[0x406b:0x40eb]), offsets=list(prg[0x1bf8:0x1c03]),
        table=list(prg[0x1cb4:0x1d70]),
        o2=stream(0xac04, 49, 253), e2=stream(0xa0b3, 37, 255),
        o3=stream(0xa46d, 97, 253), e3=stream(0x9e59, 37, 255),
        o4=stream(0xa304, 107, 253), e4=stream(0x9ddf, 43, 255),
        o53=stream(0xa6f5, 83, 253), e53=stream(0x9f1f, 29, 255),
        o54=stream(0xa291, 113, 253), e54=stream(0x9db0, 47, 255),
        o63=stream(0xa8f8, 99, 253), e63=stream(0x9fce, 35, 255),
        o64=stream(0xa1b1, 95, 253), e64=stream(0x9d70, 39, 255),
        o73=stream(0xa74a, 131, 253), e73=stream(0x9f3c, 21, 255),
        o74=stream(0xa371, 137, 253), e74=stream(0x9e0a, 21, 255))


def prove(rom, directory):
    src = directory / "WorldThreeCode.lean"
    src.write_text(generate(rom[16:32784]))
    result = subprocess.run(["nice", "ionice", "-c", "3", "lake", "env", "lean", str(src)],
                            text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="")
    result.check_returncode()
    for name in ("mazeCode", "mazePages"):
        expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in result.stdout.splitlines():
            raise ValueError(("missing or unexpected maze proof", name))
    for name in ("locations", "verified", "timing", "calibration", "lateAddresses", "lateValid"):
        lines = [line for line in result.stdout.splitlines() if line.startswith(f"'{name}' ")]
        if len(lines) != 1 or lines[0].split("'", 2)[2] not in (
                " does not depend on any axioms", " depends on axioms: [propext, Quot.sound]",
                " depends on axioms: [propext]"):
            raise ValueError(("missing or unexpected proof", name, lines))


def run_stage(core, path, rom, pads, stage, delay):
    level, start, area, column, row, tile = stage
    offset = 0x500 + column//16 % 2 * 208 + row*16 + column % 16
    fraction = extra = 0
    prev = None
    outcome = None

    def capture(frame, ram):
        nonlocal prev, outcome, fraction, extra
        if frame < start or outcome:
            return
        current = sample(ram)
        if frame == start:
            if ((ram[0x75f], ram[0x75c], ram[0x750], ram[14]) != (2, level-1, area, 8)
                    or current[:4] != (0, 0, 24, 0)):
                raise ValueError(("alignment", level, frame, current))
        elif ram[0x772] != 3 or ram[14] in (6, 11):
            outcome = ("interrupted", frame-start, prev[0], prev[2])
        else:
            event = check_meter(prev, current)
            edge, _, col, _ = current[:4]
            extra += max(0, 256*(edge-prev[0]) + ram[0x400] - fraction - 640)
            if event == "core" and col == column:
                if ram[offset] != tile or 16*(col+1) > edge+384 or 2*edge > 5*(frame-start):
                    raise ValueError(("marker", level, frame, current, ram[offset]))
                outcome = ("marker", frame-start, edge, col)
        fraction = ram[0x400]
        prev = current

    inputs = pads[:start] + [(0, 0)]*delay + pads[start:start+1500]
    for _ in replay(core, path, rom, inputs, after_frame=capture):
        if outcome:
            break
    if not outcome:
        outcome = ("timeout", 1500+delay, prev[0], prev[2])
    if not delay and outcome[0] != "marker":
        raise ValueError(("baseline", level, outcome))
    print(level, delay, *outcome, extra, flush=True)
    return extra


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--replay", nargs=2, type=Path, metavar=("CORE", "WARPLESS"))
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        prove(rom, Path(directory))
        if args.replay:
            core, movie = args.replay
            if hashlib.sha256(movie.read_bytes()).hexdigest() != (
                    "a9a3403b639cd30bd06d721ebb44449555ac64f979d95b3ce1c77642bc4ba423"):
                raise ValueError("expected TASVideos 3728M")
            pads = read_movie(movie, rom)[2:]
            path = Path(directory) / "game.nes"
            path.write_bytes(rom)
            print("level delay outcome ticks edge column extraSubpixels")
            total = 0
            for stage in STAGES:
                for delay in (0, 1, 7, 21):
                    extra = run_stage(core, path, rom, pads, stage, delay)
                    if delay == 0:
                        total += extra
            if total > 71*256:
                raise ValueError(("camera credit exceeded", total))


if __name__ == "__main__":
    main()
