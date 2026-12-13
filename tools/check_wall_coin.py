# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Pair live and cleared coins with solid and missing floor in column 29."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_background_fields import trial
from check_impede import ENTRY, Memory, PRG_DIGEST
from prove_wall_render import frames
from replay import read_rom


class CoinCPU(MPU):
    gravity = None

    def integrate(self):
        # Insert one gravity call immediately before the background call.
        # Keep all RAM writes. No intervening engine code is simulated.
        speed, fraction = self.gravity
        m = self.memory
        m[0x9f], m[0x433] = divmod(speed, 256)
        m[0x416], m[0x709] = fraction, 144
        sp = self.sp
        self.stPushWord(0xdc63)
        self.pc = 0xbf59
        for _ in range(64):
            super().step()
            if self.pc == 0xdc64 and self.sp == sp:
                self.after = (m[0xb5], m[0xce], m[0x416], m[0x9f], m[0x433])
                return
        raise ValueError("gravity did not return to the background entry")

    def step(self):
        m = self.memory
        if self.pc == 0xdc64:
            if self.gravity is not None:
                self.integrate()
            m[0x5dd:0x6ad:16] = self.tiles
            if not self.coin:
                m[0x67d] = 0
            if not self.floor:
                m[0x68d] = 0
        if self.pc in (0xdcc1, 0xdcf6, 0xdd04, 0xdd07, 0xdd44, 0xdd5e, ENTRY, 0xde05):
            self.trace.append(self.pc)
        return super().step()


def sweep_gravity(cpu):
    cpu.floor, cpu.coin = 1, 0
    print("speed fraction page raw_y raw_frac vy force origin dx out_y ok".replace(" ", "\t"))
    counts = Counter()
    for speed, fraction in product(range(1280, 1296), range(256)):
        cpu.gravity = speed, fraction
        cpu.trace = []
        result, _ = trial(cpu, "empty", 466, 175, 0, 0, 2, 0, 0, 0, 1, 0)
        origin, walls, selector, pickup = result[:4]
        dx = result[-5] - result[6]
        y, frac = divmod(175*256 + speed + fraction, 256)
        push = y >= 181
        ok = result[-1] and cpu.after == (1, y, frac, 4, 0) and not pickup
        ok &= walls == push and dx == 256*push
        if push:
            ok &= origin == "foot" and selector == 2 and cpu.memory[0xce] == 181
        else:
            ok &= 0xdd44 in cpu.trace and cpu.memory[0xce] == 176
        print(speed, fraction, *cpu.after, origin, dx, cpu.memory[0xce], ok, sep="\t")
        counts["push"] += dx > 0
        counts["failure"] += not ok
    print(dict(counts), file=sys.stderr)
    if counts["failure"] or counts["push"] != 120:
        raise SystemExit(1)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--gravity", action="store_true",
                        help="sweep the last downhill integration from Y = 175")
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = CoinCPU(memory=Memory(prg))
    cpu.tiles = list(frames(prg, bytes(2048)))[30][1]
    if args.gravity:
        return sweep_gravity(cpu)
    counts = Counter()
    print("x y coin floor origin selector dx pickup out_y trace ok".replace(" ", "\t"))
    for x, y, cpu.coin, cpu.floor in product(range(462, 468), range(168, 184), (0, 1), (0, 1)):
        cpu.trace = []
        result, _ = trial(cpu, "empty", x, y, 0, 0, 2, 0, 0, 0, 1, 0)
        origin, walls, selector, pickup = result[:4]
        dx = result[-5] - result[6]
        trace = ",".join(f"{p:04x}" for p in cpu.trace)
        ok = result[-1] and pickup == cpu.coin
        push = not cpu.coin and cpu.floor and y >= 181
        ok &= walls == push and dx == 256*push
        if push:
            ok &= origin == "foot" and selector == 2
        print(x, y, cpu.coin, cpu.floor, origin, selector, dx, pickup,
              cpu.memory[0xce], trace, ok, sep="\t")
        counts["pickup"] += pickup
        counts["push"] += dx > 0
        counts["failure"] += not ok
    print(dict(counts), file=sys.stderr)
    if counts["failure"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
