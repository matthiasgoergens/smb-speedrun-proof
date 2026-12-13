# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the last six horizontal movements independently of pipe geometry.

The first ground call clamps speed with both directions. Four airborne
Left commands follow. Compare three final ground inputs at equal force.
The mask is prescribed, as are the air and ground calls.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from check_drift_force import call
from check_raised_turns import run_to
from prove_accel import PRG_DIGEST
from replay import read_rom


def trial(prg, force, command, mask):
    cpu = MPU()
    cpu.sp = 0xfd
    cpu.p = cpu.UNUSED
    m = cpu.memory
    m[0x74e], m[14] = 3, 8
    m[0x8000:] = prg
    m[0x33], m[0x45], m[0x703] = 2, 1, 40
    m[0x57], m[0x700], m[0x705] = 40, 40, force
    m[0x6d] = 5
    pos = 5*65536
    fits = True
    for i in range(6):
        air = 0 < i < 5
        m[0x1d] = int(air)
        m[12] = 3 if i == 0 else 2 if air else command
        m[0x490] = mask if i == 5 else 3
        m[0x6fc] = m[0x0a] = m[12] + 64
        call(cpu, 0xb51c)
        if not air:
            call(cpu, 0xb58f)
        cpu.pc, stop = (0xb3ac, 0xb3b3) if air else (0xb35d, 0xb366)
        run_to(cpu, stop)
        call(cpu, 0xbf09)
        x = 65536*m[0x6d] + 256*m[0x86] + m[0x400]
        v = 256*m[0x57]+m[0x705]
        print(force, command, mask, i+1, x-pos, v, m[0x33], m[0x700])
        fits &= x-pos <= 16*((4095+456*(5-i))//256)
        pos = x
    loss = 3840-(pos-5*65536)
    print("result", force, command, mask, int(fits), loss, v)
    if fits and (loss < 1952 or (loss < 1968 and not (m[0x33] == 1 and 4088 <= v <= 4095))):
        raise ValueError((force, command, mask, loss, v))
    return fits and loss == 1952


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    hits = [(f, d, m) for f, (d, m) in product(range(256), ((1, 2), (1, 3), (0, 3)))
            if trial(prg, f, d, m)]
    if (160, 1, 2) not in hits:
        raise ValueError(("missing positive control", hits))


if __name__ == "__main__":
    main()
