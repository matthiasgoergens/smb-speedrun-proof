"""Audit MaskSpan assumptions in QuickNES across the 4-2 wall approach."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
import hashlib
from pathlib import Path
import sys
import tempfile

from hop_search import PADS, state_api
from prove_accel import PRG_DIGEST
from replay import RAM_FIELDS, read_movie, read_rom, replay


ROOT = 6780
ABS = {0x8c, 0x8d, 0x8e, 0x0e, 0x2e, 0x4e, 0x6e, 0xce, 0xee}
INDEX = {0x99, 0x9d, 0x1e, 0x3e, 0x5e, 0x7e, 0xde, 0xfe}
EXCLUDED = {0x9145, 0xdc8e, 0xf61d, 0xfdf1, 0xfa74, 0xfc3d}


def check_store(prg, row):
    pc = row[0]
    if not 0x8000 <= pc <= 0xfffd or pc in EXCLUDED:
        raise ValueError(("unexpected PC", hex(pc)))
    i = pc - 0x8000
    op = prg[i]
    if op in ABS or op in INDEX:
        base = prg[i+1] + 256*prg[i+2]
        k = 0 if op in ABS else row[2 if op == 0x99 else 1]
        lo = base % 2048
        limit = 144 if lo <= 0x400 else 80 if lo < 0x46b else 19
        if base < 8192 and 0x391 <= lo <= 0x490 and k >= limit:
            raise ValueError(("index", hex(pc), hex(base), k))
        addr = (base+k) % 65536
    elif op in (0x81, 0x91):
        addr = row[7]
    else:
        return
    if addr < 8192 and addr % 2048 == 0x490 and pc != 0xdf87:
        raise ValueError(("alias", hex(pc), hex(addr)))


def run(args, path, rom, prg):
    core = state_api(args.core)
    enable = c.c_uint.in_dll(core, "quicknes_mask_enabled")
    count = c.c_uint.in_dll(core, "quicknes_mask_count")
    log = ((c.c_uint*8)*16384).in_dll(core, "quicknes_mask_log")
    pads = read_movie(args.maru, rom)[2:]
    pending = deque(pads[:ROOT])

    def schedule():
        while pending:
            yield pending.popleft()

    stats = Counter()
    with closing(replay(args.core, path, rom, schedule())) as frames:
        for _ in range(ROOT):
            next(frames)
        size = core.retro_serialize_size()
        save = c.create_string_buffer(size)
        if not size or not core.retro_serialize(save, size):
            raise ValueError("save failed")
        enable.value = 1
        for trial in range(-1, 64):
            if not core.retro_unserialize(save, size):
                raise ValueError("restore failed")
            delay = 41 if trial == -1 else trial // 16
            pending.extend(pads[ROOT:ROOT+delay])
            pending.extend([(PADS[trial % 16], 0)]*(41-delay))
            active = []
            side = None
            for tick in range(1, 42):
                count.value = 0
                sample = next(frames)
                if trial == -1 and tick == 3:
                    state = dict(zip(RAM_FIELDS, sample))
                    if (state["player_page"], state["player_x"], state["player_y"]) != (1, 210, 126):
                        raise ValueError("unexpected Maru frame 6783")
                if not 0 < count.value <= len(log):
                    raise ValueError(("instruction count", count.value))
                for j in range(count.value):
                    row = log[j]
                    pc = row[0]
                    if active:
                        if row[3] != mask and (prev != 0xdf87 or row[3] & ~mask):
                            raise ValueError(("mask", trial, tick, hex(prev), mask, row[3]))
                        if row[4] != active[0][-1]:
                            raise ValueError(("speed change", trial, tick, hex(prev), row[4]))
                        check_store(prg, row)
                    if pc == 0xdf4b:
                        side = row[5]
                    elif pc == 0xdf8a and tick <= 40:
                        if side not in (1, 2) or row[3] & side:
                            raise ValueError(("side", side, row[3]))
                        active.append((tick, side, row[6], row[3], row[4]))
                        side = None
                    elif pc in (0xb35d, 0xb3ac):
                        for start, bit, pixel, old, speed in active:
                            print(trial, start, bit, pixel, old, speed, tick, hex(pc), row[3], row[4])
                            if speed != row[4]:
                                raise ValueError(("speed", trial, tick, speed, row[4]))
                            stats[bit, "zero" if speed == 0 else "other"] += 1
                        active.clear()
                    if active:
                        mask, prev = row[3], pc
            for event in active:
                print(trial, *event, "unfinished")
                stats[event[1], "unfinished"] += 1
        enable.value = 0
    print(sorted(stats.items()), file=sys.stderr)
    if stats != {(1, "zero"): 133, (1, "other"): 4, (2, "zero"): 4}:
        raise ValueError("unexpected coverage")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected NTSC cartridge")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        run(args, path, rom, prg)
