"""Two QuickNES updates from prescribed NTSC 4-2 pre-landing states."""

import argparse
from collections import Counter, deque
from contextlib import closing, contextmanager
import ctypes as c
import hashlib
from itertools import product
from pathlib import Path
import sys
import tempfile

from hop_search import PADS, state_api
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay


ROOT = 6783


@contextmanager
def map_fixture(args, path, rom):
    core = state_api(args.core)
    enable = c.c_uint.in_dll(core, "quicknes_mask_enabled")
    count = c.c_uint.in_dll(core, "quicknes_mask_count")
    log = ((c.c_uint*8)*16384).in_dll(core, "quicknes_mask_log")
    pending = deque(read_movie(args.maru, rom)[2:ROOT+2])
    ram = None

    def capture(frame, memory):
        nonlocal ram
        ram = memory

    def schedule():
        while pending:
            yield pending.popleft()

    with closing(replay(args.core, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in range(ROOT):
            next(frames)
        if (ram[0x6d], ram[0x86], ram[0xce], ram[0x67d]) != (1, 210, 126, 0xc2):
            raise ValueError("unexpected map")
        size = core.retro_serialize_size()
        save = c.create_string_buffer(size)
        if not size or not core.retro_serialize(save, size):
            raise ValueError("save failed")
        enable.value = 1
        def restore():
            if not core.retro_unserialize(save, size):
                raise ValueError("restore failed")

        def update():
            count.value = 0
            next(frames)
            if not 0 < count.value <= len(log):
                raise ValueError(("instruction count", count.value))
            return log, count.value

        try:
            yield ram, pending, restore, update
        finally:
            enable.value = 0


def run(args, path, rom):
    def step():
        log, size = update()
        pcs = Counter()
        side = 0
        for j in range(size):
            pc = log[j][0]
            if pc in (0xb35d, 0xb3ac, 0xdd44, 0xdf4b):
                pcs[pc] += 1
                if pc == 0xdf4b:
                    side = log[j][5]
        if pcs[0xb35d]+pcs[0xb3ac] != 1 or pcs[0xdf4b] > 1:
            raise ValueError(("unexpected motion", pcs))
        return (pcs[0xb3ac], pcs[0xdd44], side, ram[0x6d]*256+ram[0x86], ram[0xce],
                ram[0x57], ram[0x705], ram[0x1d], ram[0x33])

    counts = Counter()
    print("base x dy speed force head jump right air1 land1 side1 x1 y1 v1 f1 state1 face1 "
          "air2 land2 side2 x2 y2 v2 f2 state2 face2")
    with map_fixture(args, path, rom) as (ram, pending, restore, update):
        for case in product((128, 144, 160, 176), range(474, 488), range(5),
                            ((1, 255), (2, 128), (3, 255), (10, 255)),
                            (0x52, 0x23), (0, 1), (0, 1)):
            if case[0] == 128 and case[4] == 0x23:
                continue
            base, x, dy, (speed, force), head, jump, right = case
            restore()
            ram[0x86], ram[0x400] = x-256, 0
            ram[0x57], ram[0x705], ram[0x700] = speed, force, speed
            ram[0x45], ram[0x33], ram[0x490] = 1, 2, 255
            ram[0xce], ram[0x416] = base+dy-1, 0
            ram[0x9f], ram[0x433], ram[0x1d] = 1, 128, 1
            ram[0x67d], ram[0x784] = 0, 0
            if base == 128:
                head = ram[0x63e]
            else:
                ram[0x64e+base-144] = head
            pending.extend(((PADS[2], 0), (PADS[2+jump+8*right], 0)))
            first, second = step(), step()
            print(base, x, dy, speed, force, head, jump, right, *first, *second)
            passed = x >= 478
            if first != (1, 1, 2 if passed else 1, x-int(not passed), base,
                         speed if passed else 0, force, 0, 2):
                raise ValueError(("first landing", case, first))
            escape = passed and base == 128 and jump
            expected_speed = (speed + 2*right if escape else
                              speed+2 if passed and right and not jump else 0)
            if (second[:3] != (jump, 1-jump, 2 if escape or (passed and not jump) else 1)
                    or second[4] != base-4*jump or second[7] != jump
                    or second[5] != expected_speed):
                raise ValueError(("jump or ground control", case, second))
            if speed == 2:
                pair = (first[0] and second[0] and first[8] != 1 and second[8] != 1
                        and 523 < first[5]*256+first[6] <= 711
                        and 939 < second[5]*256+second[6])
                if pair != (escape and right):
                    raise ValueError(("first pair", case, first, second))
            counts[base, first[2], jump, second[0], second[1], second[2], second[5] > 0] += 1
    print(sorted(counts.items()), file=sys.stderr)


def main(run, description):
    parser = argparse.ArgumentParser(description=description)
    for name in ("core", "rom", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        parser.error("expected NTSC cartridge")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        run(args, path, rom)


if __name__ == "__main__":
    main(run, __doc__)
