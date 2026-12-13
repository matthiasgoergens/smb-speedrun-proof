"""Repeated jumps from prescribed lower landings in the NTSC 4-2 wall."""

from collections import Counter
from itertools import product
import sys

from check_air_pair import main, map_fixture
from hop_search import PADS


def run(args, path, rom):
    counts = Counter()
    checked = Counter()
    print("base x head pattern tick pad probe air land side xout y vy state tile timer vx force")
    with map_fixture(args, path, rom) as (ram, pending, restore, update):
        for case in product((144, 160, 176), range(474, 488), (0x52, 0x23, 0), range(4)):
            base, x, head, pattern = case
            restore()
            slot = 0x64e + base-144
            ram[slot], ram[0x67d], ram[0x784] = head, 0, 0
            ram[0x86], ram[0x400], ram[0x490] = x-256, 0, 255
            ram[0x57], ram[0x705], ram[0x700] = 0, 128, 0
            ram[0x45], ram[0x33] = 2, 2
            ram[0xce], ram[0x416] = base, 0
            ram[0x9f], ram[0x433], ram[0x1d], ram[13] = 0, 0, 0, 0
            inside = True
            result = "confined"
            for tick in range(24):
                # Pulse A whenever grounded. Change horizontal input independently.
                horizontal = (0, 4, 8, (0, 8, 4, 12)[tick % 4])[pattern]
                pad = 2 + int(not ram[0x1d]) + horizontal
                pending.append((PADS[pad], 0))
                log, length = update()
                air = land = side = 0
                probe = -1
                for k in range(length):
                    pc = log[k][0]
                    if pc == 0xdcc1:
                        probe = log[k][6]
                    elif pc == 0xb3ac:
                        air += 1
                    elif pc == 0xdd44:
                        land += 1
                    elif pc == 0xdf4b:
                        side = log[k][5]
                y = ram[0xce]
                print(*case, tick, pad, probe, air, land, side, 256*ram[0x6d]+ram[0x86],
                      y, ram[0x9f], ram[0x1d], ram[slot], ram[0x784], ram[0x57], ram[0x705])
                if tick == 0 and (air != 1 or y != base-4):
                    raise ValueError(("initial jump", case, air, y))
                if not inside:
                    continue
                if not 472 <= probe <= 487:
                    result = "left column" if probe >= 0 else "no head probe"
                    inside = False
                elif not base-5 <= y <= base:
                    result = "escaped"
                    inside = False
                if inside and head:
                    checked[head] += 1
                    if ram[0x1d] == 0:
                        if y != base:
                            raise ValueError(("ground height", case, tick))
                    elif y >= base or ram[0x9f] >= 128:
                        raise ValueError(("air state", case, tick))
            counts[head, result] += 1
    print(sorted(counts.items()), sorted(checked.items()), file=sys.stderr)
    if any(counts[head, "escaped"] for head in (0x52, 0x23)) or not counts[0, "escaped"]:
        raise ValueError("unexpected height escape or insensitive control")
    if any(counts[head, "no head probe"] for head in (0x52, 0x23, 0)):
        raise ValueError("missing head probe")


if __name__ == "__main__":
    main(run, __doc__)
