# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Replay isolated gravity and foot calls for three interrupted 4-2 falls."""

import argparse
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from check_drift_landing import observe
from check_nine_probes import advance
from prove_accel import PRG_DIGEST
from replay import read_rom


def descent(cpu, offset, miss):
    # Ignore collisions to identify a single missing offset among nine.
    m = cpu.memory
    m[:2048] = bytes(2048)
    m[0x6d] = 1  # X page for pixels 468–483
    y, v = 7*4096 + offset, 0
    m[0xb5], m[0xce], m[0x416] = 1, y//256, y%256
    gaps = []
    for k in range(9):
        if k:
            y, v = advance(cpu, y, v, 144, (offset, k))
        if y % 4096 < 1280:
            gaps.append((k, y, v, bytes(m[:2048])))
    if len(gaps) != 1 or gaps[0][0] != miss or gaps[0][2] <= 0:
        raise ValueError(("unexpected landing windows", offset, [g[:3] for g in gaps]))
    return gaps[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    print("offset k y speed pixel tile down left right pc high fraction")
    for offset, miss in [(3216, 5), (2352, 6), (1344, 7)]:
        k, y, v, ram = descent(cpu, offset, miss)
        for x, tile, down in product(range(468, 484), (0, 0x52, 0x23), (0, 4)):
            result = observe(cpu, ram, x, y//256, 0, tile, down, speed=v)
            print(offset, k, y, v, x, tile, down, *result)
            expected = (tile if x >= 477 else 0, tile, "0xdd5e",
                        *divmod(0 if tile else v, 256))
            if result != expected:
                raise ValueError((offset, k, x, tile, down, result, expected))


if __name__ == "__main__":
    main()
