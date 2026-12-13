# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Find the latest starting Y for ten probes and replay an extremal path."""

import argparse
import csv
import hashlib
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_fall_rates import prepare, update
from prove_accel import PRG_DIGEST
from replay import read_rom


def step(v, g):
    w = v + g
    return 1024 if w >= 1024 and w % 256 >= 128 else w


def tables(rates, limit):
    # Bit y means a probe at packed height y can complete the suffix.
    # Below 207 pixels even the highest speed used here cannot wrap Y.
    mask = sum(((1 << 2816)-1) << (4096*i+1280) for i in range(13))
    mask &= (1 << (207*256))-1
    layers = [[mask]*(limit+1+9*144)]
    for left in range(1, 10):
        prev = layers[-1]
        current = []
        for v in range(limit+1+(9-left)*144):
            reachable = 0
            for w in {step(v, g) for g in rates}:
                reachable |= prev[w]
            current.append(mask & (reachable >> v))
        layers.append(current)
    return layers


def forward(rates, limit, lower):
    # Cross-check the threshold in the opposite direction. Start with
    # all heights at or above the numerical lower bound, then propagate.
    valid = (1 << (207*256))-1
    for i in range(13):
        valid &= ~(((1 << 1280)-1) << (4096*i))
    states = dict.fromkeys(range(limit+1), valid & ~((1 << lower)-1))
    for _ in range(9):
        following = {}
        for v, bits in states.items():
            reached = bits << v & valid
            if reached:
                for g in rates:
                    w = step(v, g)
                    following[w] = following.get(w, 0) | reached
        states = following
    return bool(states)


def replay(cpu, rows, rates, layers, name, limit, expected):
    initial = layers[-1]
    if any(initial[:1408]) or not initial[1551] >> (2544+4*4096) & 1:
        raise ValueError("speed bound or known witness failed")
    y, v = max((bits.bit_length()-1, v) for v, bits in enumerate(initial[:limit+1]))
    if y != expected:
        raise ValueError((name, limit, y, expected))
    if not forward(rates, limit, y) or forward(rates, limit, y+1):
        raise ValueError(("forward search", name, limit, y))
    print(name, limit, y, v, file=sys.stderr)
    prepare(cpu, bytes(2048), 0xbf59)
    for i in reversed(range(9)):
        if i < 8:
            cpu.pc = 0xbf59
            cpu.stPushWord(0x7fff)
        g = next(g for g in rates if layers[i][step(v, g)] >> (y+v) & 1)
        y, v = update(cpu, rows, f"{name}-{limit}", y, v, g)
        if y >= 207*256 or y % 4096 < 1280:
            raise ValueError(("miss", name, limit, i, y, v))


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
    rows.writerow(("case", "y", "speed", "rate", "next_y", "next_speed", "offset"))
    for name, rates, low, high in (("dry", (96, 112, 144), 35348, 35348),
                                   ("interval", range(96, 145), 35350, 39134)):
        layers = tables(rates, 4095 if name == "dry" else 2047)
        replay(cpu, rows, rates, layers, name, 1551, low)
        replay(cpu, rows, rates, layers, name, 2047, high)
        if name == "dry":
            replay(cpu, rows, rates, layers, name, 4095, high)


if __name__ == "__main__":
    main()
