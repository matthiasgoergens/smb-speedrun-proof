"""Probe the possible 4-2 skid reset on a QuickNES wall map.

The grounded states are prescribed, including the off-grid controls.
This tests the local collision assumptions, not reachability.
"""

from collections import Counter
from itertools import product
import sys

from check_air_pair import main, map_fixture
from check_drift_average import sample
from hop_search import PADS


def run(args, path, rom):
    counts = Counter()
    print("pixel base offset speed face fraction pad fresh air wall x z y mode dx large inside")
    with map_fixture(args, path, rom) as (ram, pending, restore, update):
        for case in product(range(469, 479), (128, 144, 160, 176), (0, 6),
                            (1280, 1999, 2415), (1, 2), (0, 240), PADS, (0, 1)):
            pixel, base, offset, speed, face, fraction, pad, fresh = case
            restore()
            ram[0x86], ram[0x400] = pixel-256, fraction
            ram[0x57], ram[0x705] = divmod(speed, 256)
            ram[0x700] = ram[0x57]
            ram[0x45], ram[0x33], ram[0x490] = 1, face, 255
            ram[0xce], ram[0x416] = base+offset, 0
            ram[0x9f], ram[0x433], ram[0x1d] = 0, 0, 0
            ram[0x67d], ram[0x784] = 0, 0
            if fresh:
                ram[13] &= 127
            pending.append((pad, 0))
            log, size = update()
            air = ground = wall = 0
            for i in range(size):
                pc = log[i][0]
                if pc == 0xb35d:
                    ground += 1
                elif pc == 0xb3ac:
                    air += 1
                elif pc == 0xdf4b:
                    wall += 1
            if air+ground != 1:
                raise ValueError(("motion calls", case, air, ground))
            x, z, _, _ = sample(ram)
            dx = x - (256*pixel+fraction)
            large = int(z <= 255 and dx > 64)
            inside = int(463*256 <= x < 479*256)
            counts[fresh, offset, air, large, inside] += 1
            print(*case, air, wall, x, z, ram[0xce], ram[0x1d], dx, large, inside)
    print(sorted(counts.items()), file=sys.stderr)
    if sum(counts.values()) != 30720:
        raise ValueError("incomplete grid")
    if any(n for (_, offset, air, large, inside), n in counts.items()
           if (offset == 0 or air) and large and inside):
        raise ValueError("large reset from aligned or airborne motion")
    if not counts[1, 0, 1, 0, 1] or not counts[0, 6, 0, 1, 1] or not counts[0, 0, 0, 1, 0]:
        raise ValueError("missing jump, off-grid or outside-region control")


if __name__ == "__main__":
    main(run, __doc__)
