# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the variable-rate proof and its initial-state counterexample."""

import argparse
import csv
import hashlib
from pathlib import Path
from random import Random
import sys

from py65.devices.mpu6502 import MPU

from check_rising_gravity import prepare
from prove_accel import PRG_DIGEST
from replay import read_rom


def update(cpu, rows, case, y, v, rate, *, wrap=False):
    m = cpu.memory
    m[0xce], m[0x416] = divmod(y, 256)
    m[0x9f], m[0x433] = divmod(v, 256)
    m[0x709] = rate
    for _ in range(50):
        cpu.step()
        if cpu.pc == 0x8000 and cpu.sp == 0xfd:
            break
    else:
        raise ValueError(("gravity return", cpu.pc, cpu.sp))
    z = 256*m[0xce] + m[0x416]
    w = 256*m[0x9f] + m[0x433]
    expected = v + rate
    if expected >= 1024 and expected % 256 >= 128:
        expected = 1024
    rows.writerow((case, y, v, rate, z, w, z % 4096))
    if (z, w) != ((y+v) % 65536 if wrap else y+v, expected):
        raise ValueError((case, y, v, rate, z, w, expected))
    return z, w


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--seed", type=lambda x: int(x, 0), default=0x709)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rows = csv.writer(sys.stdout)
    rows.writerow(("case", "y", "speed", "rate", "next_y", "next_speed", "offset"))
    rng = Random(args.seed)
    for v in range(8192):
        ram = rng.randbytes(2048)
        for rate in range(96, 145):
            prepare(cpu, ram, 0xbf59)
            update(cpu, rows, "grid", rng.randrange(207*256), v, rate)

    # Keep the returned position and velocity. Only the force is selected
    # externally between calls. The control must leave the band.
    for first in (112, 144):
        y, v = 4*4096+2544, 1551
        offsets = [y % 4096]
        prepare(cpu, bytes(2048), 0xbf59)
        for i, rate in enumerate((first, 144, 112, 144, 112, 144, 112, 96, 96)):
            if i:
                cpu.pc = 0xbf59
                cpu.stPushWord(0x7fff)
            y, v = update(cpu, rows, f"first-{first}", y, v, rate)
            offsets.append(y % 4096)
        if (min(offsets) >= 1280) != (first == 112):
            raise ValueError(("band", first, offsets))


if __name__ == "__main__":
    main()
