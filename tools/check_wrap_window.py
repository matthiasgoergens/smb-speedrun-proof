# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check page updates without a break between saved input and collision."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
from random import Random
import sys

from py65.devices.mpu6502 import MPU

from check_pad_window import setup, vertical
from check_probe_height import step
from prove_accel import PRG_DIGEST
from replay import read_rom


WRAPS = ((52991, 15903, 96), (51755, 16399, 112), (52551, 16911, 96))


def trial(cpu, rng, pad, state, tile, page, y, v, rate):
    setup(cpu, rng, pad, state, y//256, v, tile)
    m = cpu.memory
    m[0x416], m[0xb5], m[0x70a] = y % 256, page, rate
    reached = []
    for _ in range(1536):
        pc = cpu.pc
        if pc in (0xbf59, 0xb12e, 0xdc86, 0xdc98, 0xdcf6, 0xb15d):
            reached.append(pc)
            before = pc == 0xbf59
            expected = (y, v) if before else ((y+v) % 65536, step(v, rate))
            if vertical(m) != expected or m[0xb5] != page + int(not before):
                raise ValueError(("vertical state", reached, vertical(m), m[0xb5]))
            if before and m[0x709] != rate:
                raise ValueError(("force", m[0x709], rate))
            if pc in (0xdcf6, 0xb15d):
                route = [0xbf59, 0xb12e, 0xdc86] + ([0xb15d] if page else [0xdc98, 0xdcf6])
                if reached != route:
                    raise ValueError(("route", reached, route))
                return m[0xb5], *vertical(m), hex(pc)
        cpu.step()
    raise ValueError(("no exit", reached, hex(cpu.pc)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--seed", type=int, default=0xdc86)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rng = Random(args.seed)
    counts = Counter()
    print("seed pad state tile page y v rate next_page next_y next_v exit")
    for pad, state, tile, case in product(range(256), (1, 2), (0, 0x52), WRAPS):
        # Pair the two page values with identical initial registers and RAM.
        saved = rng.getstate()
        for page in (0, 1):
            rng.setstate(saved)
            fixture = (pad, state, tile, page, *case)
            try:
                result = trial(cpu, rng, *fixture)
            except ValueError as error:
                raise ValueError((args.seed, fixture)) from error
            print(args.seed, *fixture, *result)
            counts[page, result[-1]] += 1
    print(counts, file=sys.stderr)


if __name__ == "__main__":
    main()
