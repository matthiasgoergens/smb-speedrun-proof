# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Test the 4-2 probe layout at zero speed without a movie.

The unit is a synthetic background call from $DC64. Pair the solid and
empty layouts at every height, direction and position. Keep the caller's
probe entries separate since a landing can change Y before the side loop.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_background_fields import trial
from check_impede import ENTRY, Memory, PRG_DIGEST
from check_wall_mask import position
from replay import read_rom


class ProbeCPU(MPU):
    def step(self):
        if self.pc in (0xdcf6, 0xdd5e, ENTRY):
            m = self.memory
            y = m[0xce]
            if self.pc == 0xdcf6:
                cells = [0x64d + 16*((y-112)//16)]
            else:
                cells = range(0x61d, 0x68d if y >= 168 else 0x67d, 16)
            self.entries.append((self.pc, position(m), y, m[0xeb], any(m[a] for a in cells)))
        return super().step()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = ProbeCPU(memory=Memory(prg))
    counts = Counter()
    print("x y direction layout origin selector dx entries ok".replace(" ", "\t"))
    for x, y, direction, layout in product(range(462, 469), range(72, 184),
                                            (1, 2), ("empty", "column")):
        cpu.entries = []
        result, _ = trial(cpu, layout, x, y, 0, 0, direction, 0, 0, 0, 1, 0)
        origin, walls, selector = result[:3]
        dx = result[-5] - result[6]
        ok = result[-1] and (layout != "empty" or not walls)
        if walls:
            pc = 0xdcf6 if origin == "foot" else 0xdd5e
            ok &= [e[0] for e in cpu.entries][-2:] == [pc, ENTRY]
            _, raw, height, index, occupied = cpu.entries[-2]
            ok &= raw == x*256 and cpu.entries[-1][1] == raw
            ok &= index == 14 and not occupied
            if origin == "side":
                ok &= 72 <= height < 184
            if dx > 0:
                counts["push"] += 1
                ok &= origin == "foot" and x == 468 and direction == 2
                ok &= 117 <= height <= 175 and height % 16 >= 5
            if height != y and origin == "side":
                counts["side_height_change"] += 1
        if layout == "column" and x == 468 and 117 <= y <= 175 and y % 16 >= 5:
            ok &= origin == "foot" and dx == (256 if direction == 2 else -256)
        trace = ",".join(f"{p:04x}/{pos}/{h}/{i}/{int(cell)}"
                         for p, pos, h, i, cell in cpu.entries)
        print(x, y, direction, layout, origin, selector, dx, trace, ok, sep="\t")
        counts[origin] += 1
        counts["failure"] += not ok
    print(dict(counts), file=sys.stderr)
    if counts["failure"] or not counts["push"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
