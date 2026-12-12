# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Verify 8-4 transfer records and loop code, then exercise both loop branches."""

import argparse
from pathlib import Path
import hashlib
import subprocess
import tempfile

from py65.devices.mpu6502 import MPU

from check_loop import reach
from prove_accel import PRG_DIGEST
from replay import read_rom


def generate(prg):
    template = Path(__file__).with_name("castle-path.lean.in").read_text()
    return template.format(table=list(prg[0x1cb4:0x1d70]),
        enemies=list(prg[0x1e1f:0x1e1f+58]), pool=list(prg[0x219b:0x219b+20]),
        objects=list(prg[0x23fc:0x23fc+111]), wet=list(prg[0x2ec2:0x2ec2+25]),
        code=list(prg[0x406b:0x412f]), reset=list(prg[0x1bf8:0x1c03]))


def prove(prg):
    with tempfile.TemporaryDirectory() as directory:
        src = Path(directory) / "CastleCode.lean"
        src.write_text(generate(prg))
        result = subprocess.run(["nice", "ionice", "-c", "3", "lake", "env", "lean", str(src)],
                                text=True, stdout=subprocess.PIPE)
        print(result.stdout, end="", flush=True)
        result.check_returncode()
        for name in ("rewind", "shift", "fence", "locations", "layout"):
            if not any(f"'{name}' {expected}" in result.stdout.splitlines() for expected in (
                    "does not depend on any axioms", "depends on axioms: [propext]",
                    "depends on axioms: [propext, Classical.choice, Quot.sound]")):
                raise ValueError(("unexpected proof", name))


def exercise(prg):
    cpu = MPU()
    ram = cpu.memory
    ram[0x8000:] = prg

    def trial(page, y, state, flag=1, column=0):
        ram[0x75f], ram[0x725], ram[0x726], ram[0x745] = 7, page, column, flag
        ram[0x71a], ram[0x739] = page-2, 44
        ram[0xce], ram[0x1d] = y, state
        cpu.pc, cpu.sp, cpu.p = 0xc0cc, 0xfd, cpu.UNUSED
        stop = reach(cpu, {0xc11f, 0xc12f})
        actual = stop, ram[0x71a], ram[0x739]
        reset = flag != 0 and column == 0 and (y, state) != (240, 0)
        expected = (0xc11f, page-6, 0) if reset else (0xc12f, page-2, 44)
        if actual != expected:
            raise ValueError((page, y, state, flag, column, actual, expected))
        return int(reset)

    for page in (6, 11, 16):
        count = sum(trial(page, y, state) for y in range(256) for state in range(256))
        trial(page, 0, 0, flag=0)
        trial(page, 0, 0, column=1)
        trial(page, 0, 0, flag=255)
        print(page, count, "rewinds out of 65536, plus three controls")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected World NTSC")
    prove(prg)
    exercise(prg)


if __name__ == "__main__":
    main()
