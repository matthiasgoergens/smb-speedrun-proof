"""Certify World 3 finish markers and check the parser on warpless inputs."""

import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile

from check_warp import sample
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay


# Level, first control, area, finish column, marker row and tile.
STAGES = [(2, 19210, 53, 209, 1, 0x25), (3, 21227, 32, 151, 1, 0x25),
          (4, 22887, 99, 141, 6, 0xc5)]


def prove(rom, directory):
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")

    def stream(address, size, stop):
        data = prg[address-0x8000:address-0x8000+size]
        if len(data) != size or data[-1] != stop:
            raise ValueError(("stream", address))
        return list(data)

    template = Path(__file__).with_name("world-three.lean.in").read_text()
    src = directory / "WorldThreeCode.lean"
    src.write_text(template.format(
        table=list(prg[0x1cb4:0x1d70]),
        o2=stream(0xac04, 49, 253), e2=stream(0xa0b3, 37, 255),
        o3=stream(0xa46d, 97, 253), e3=stream(0x9e59, 37, 255),
        o4=stream(0xa304, 107, 253), e4=stream(0x9ddf, 43, 255)))
    result = subprocess.run(["nice", "ionice", "-c", "3", "lake", "env", "lean", str(src)],
                            text=True, stdout=subprocess.PIPE)
    print(result.stdout, end="")
    result.check_returncode()
    for name in ("locations", "verified", "timing", "calibration"):
        lines = [line for line in result.stdout.splitlines() if line.startswith(f"'{name}' ")]
        if len(lines) != 1 or lines[0].split("'", 2)[2] not in (
                " does not depend on any axioms", " depends on axioms: [propext, Quot.sound]",
                " depends on axioms: [propext]"):
            raise ValueError(("missing or unexpected proof", name, lines))
