# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Run NTSC gravity and the background page and height gates in isolation."""

import argparse
from collections import Counter
import csv
import hashlib
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_fall_rates import prepare
from check_probe_height import step
from prove_accel import PRG_DIGEST
from replay import read_rom


def gate(cpu):
    cpu.pc = 0xdc64
    cpu.stPushWord(0x7fff)
    checked_page = checked_height = False
    for _ in range(32):
        checked_page |= cpu.pc == 0xdc86
        checked_height |= cpu.pc == 0xdc91
        if cpu.pc == 0xdc98 and checked_height and cpu.sp == 0xfb:
            return "open"
        if cpu.pc == 0x8000 and checked_page and cpu.sp == 0xfd:
            return "height" if checked_height else "page"
        cpu.step()
    raise ValueError(("gate", hex(cpu.pc), cpu.sp))


def trial(cpu, rows, case, y, v, rate, reset=False):
    prepare(cpu, bytes(2048), 0xbf59)
    m = cpu.memory
    m[0x0e], m[0x1d], m[0xb5] = 8, 1, 1
    m[0xce], m[0x416] = divmod(y, 256)
    m[0x9f], m[0x433] = divmod(v, 256)
    m[0x709] = rate
    for _ in range(50):
        cpu.step()
        if cpu.pc == 0x8000 and cpu.sp == 0xfd:
            break
    else:
        raise ValueError(("gravity", hex(cpu.pc), cpu.sp))
    page = m[0xb5]
    z = 256*m[0xce] + m[0x416]
    w = 256*m[0x9f] + m[0x433]
    if reset:
        m[0xb5] = 1
    result = gate(cpu)
    row = (case, y, v, rate, page, z, w, m[0xb5], result)
    rows.writerow(row)
    if (page, z, w) != (1 + (y+v)//65536, (y+v) % 65536, step(v, rate)):
        raise ValueError(("gravity mismatch", row))
    if not reset and y+v >= 65536:
        expected = "page"
    else:
        expected = "height" if z >= 207*256 else "open"
    if result != expected or m[0xb5] != (1 if reset else page):
        raise ValueError(("gate mismatch", row))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rows = csv.writer(sys.stdout)
    rows.writerow(("case", "y", "speed", "rate", "gravity_page", "next_y",
                   "next_speed", "gate_page", "result"))
    counts = Counter()
    for v in range(32768):
        for rate in (96, 112, 144):
            for end in (207*256-1, 207*256, 65535, 65536):
                y = end-v
                if y < 65536:  # A stationary player cannot cross the page.
                    counts[trial(cpu, rows, "boundary", y, v, rate)] += 1
    print("boundary", counts, file=sys.stderr)

    # Isolate all three wrapping updates from check_probe_height.py --wrap.
    # Re-run each with just the returned page changed before collision.
    for i, y, v, rate in ((1, 52991, 15903, 96), (5, 51755, 16399, 112),
                          (9, 52551, 16911, 96)):
        normal = trial(cpu, rows, f"wrap-{i}", y, v, rate)
        reset = trial(cpu, rows, f"reset-{i}", y, v, rate, reset=True)
        if (normal, reset) != ("page", "open"):
            raise ValueError(("control", i, normal, reset))


if __name__ == "__main__":
    main()
