"""Check projected timer histories against instruction-level QuickNES traces."""

import argparse
import ctypes as c
from pathlib import Path
import tempfile

from check_castle import BOUNDARIES, jump_trials
from replay import read_movie, read_rom, replay


DIRECT = {0xC3AF, 0xC4B9, 0xC5C9, 0xC644, 0xC6F7}
INDEXED = {0xBA63, 0xC568, 0xC9AC, 0xCA4E, 0xD0C5, 0xD136, 0xD407}
GUARDS = {18: 0xC3A4, 20: 0xC4A8, 21: 0xC5A3, 22: 0xC63D, 23: 0xC69C}
BY_X = {0x9D, 0x1E, 0x3E, 0x5E, 0x7E, 0xDE, 0xFE}


def inspect(prg, events, start, end):
    timer = 0
    reload = None
    indirect = absolute = 0
    decrements = []
    owners = []
    initial = {}
    pending = None
    guards = []
    dispatches = {}
    cleared = None
    maxima = [0, 0]
    for frame, row in events:
        pc, op, a, x, y, old, pointer, owner, sixth, queue, cursor, obj, kind = row
        if sixth or queue or (cleared and owner):
            raise ValueError(("slot or owner", frame, row))
        if not owners or owners[-1][1] != owner:
            owners.append((frame, owner))
        if pc == 0x9077 and y == 0x68:
            if a or cleared:
                raise ValueError(("owner reset", frame, row))
            cleared = frame
        if pc == 0xC047 and x == 5:
            dispatches[cursor] = dispatches.get(cursor, 0) + 1
        if old != timer or not 0x8000 <= pc <= 0xFFFD or prg[pc-0x8000] != op:
            raise ValueError(("timer or fetch", frame, row, timer))
        if pc == 0xC26C:
            if pending or x >= 6 or kind >= 55:
                raise ValueError(("initialisation", frame, row, pending))
            initial[kind] = initial.get(kind, 0) + 1
            if kind in GUARDS:
                pending = (frame, x, kind, 0xC7A0)
        elif pc == 0xC7A0 or pc in GUARDS.values():
            if pending != (frame, x, kind, pc):
                raise ValueError(("dispatch", frame, row, pending))
            if pc == 0xC7A0:
                pending = (frame, x, kind, GUARDS[kind])
            else:
                guards.append((frame, x, kind, old))
                pending = None if old else (frame, x, kind, 0xC5C9)
        if pc == 0xC208 and a == 45:
            if pending:
                raise ValueError(("unfinished dispatch", pending))
            print("initial IDs", initial, "guards (frame, slot, ID, timer)", guards)
            if not cleared or [v for _, v in owners] != [0, 36, 0]:
                raise ValueError(("missing owner clear", frame, owners))
            if not dispatches.get(53) or set(dispatches) - {9, 21, 27, 37, 49, 51, 53}:
                raise ValueError(("unexpected slot 5 records", dispatches))
            if reload is None or frame != end or x != 1:
                raise ValueError(("Bowser", frame, row))
            print("owner", owners, "cleared", cleared, "slot 5", dispatches)
            print("reset", start, "reload", reload, "Bowser", frame, "timer", timer,
                  "absolute", absolute, "indirect", indirect, "max indices", maxima,
                  "decrements", decrements)
            return
        if op in (0x95, 0xB5, 0xAD):
            continue
        if op in (0x81, 0x91):
            addr = (pointer + (y if op == 0x91 else 0)) % 65536
            if addr < 8192 and addr % 2048 >= 0x700:
                raise ValueError(("indirect region", frame, row, addr))
            indirect += 1
            continue
        absolute += 1
        base = int.from_bytes(prg[pc-0x7FFF:pc-0x7FFD], "little")
        k = x if op in BY_X else y if op == 0x99 else 0
        if base < 8192 and 0x690 <= base % 2048 <= 0x78F:
            band = int(base % 2048 >= 0x700)
            maxima[band] = max(maxima[band], k)
            if k >= (128, 46)[band]:
                raise ValueError(("index", frame, row, base, k))
        if pc in INDEXED and k == 5 and (pc != 0xC9AC or reload is not None or a):
            raise ValueError(("slot five", frame, row))
        if pc == 0x8FED and (a or reload is not None):
            raise ValueError(("setup", frame, row))
        addr = (base+k) % 65536
        if addr >= 8192 or addr % 2048 != 0x78F:
            continue
        if pc in DIRECT:
            if pc != 0xC5C9 or reload is not None or a != 207:
                raise ValueError(("reload", frame, row))
            if pending != (frame, x, 21, pc):
                raise ValueError(("missing flame guard", frame, row, pending))
            pending = None
            timer, reload = a, frame
        elif pc == 0x8113:
            if not timer or frame == reload or frame in decrements:
                raise ValueError(("service", frame, row))
            timer -= 1
            decrements.append(frame)
        elif pc not in (0xC9AC, 0x8FED):
            raise ValueError(("unclassified", frame, row))
    raise ValueError("missing Bowser")


def compare(args, path, rom, pads, end):
    core = c.CDLL(str(args.traced.resolve()))
    count = c.c_uint.in_dll(core, "retro_timer_count")
    samples = ((c.c_uint * 13) * 8192).in_dll(core, "retro_timer_samples_v2")
    reference = []
    for _ in replay(args.stock, path, rom, pads, after_frame=lambda _, r: reference.append(bytes(r))):
        pass
    count.value = 0
    events = []
    start = frames = 0

    def capture(frame, ram):
        nonlocal start, frames
        frames += 1
        if count.value > len(samples) or bytes(ram) != reference[frame-1]:
            raise ValueError(("trace mismatch or overflow", frame, count.value))
        if frame >= end-400:
            for sample in samples[:count.value]:
                if sample[0] == 0x8FED and sample[3] == 15:
                    if start or sample[2]:
                        raise ValueError(("unexpected reset", frame))
                    start = frame
                elif start:
                    events.append((frame, tuple(sample)))
        count.value = 0

    for _ in replay(args.traced, path, rom, pads, after_frame=capture):
        pass
    if not start or frames != len(reference) or len(reference) != len(pads):
        raise ValueError(("incomplete trace", frames, start))
    inspect(rom[16:32784], events, start, end)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "traced", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for i, movie in enumerate((args.happy, args.maru)):
            entry = BOUNDARIES[i][4]
            pads = read_movie(movie, rom)[2:]
            end = entry + (168, 172)[i]
            compare(args, path, rom, pads[:end], end)
            generated = dict(jump_trials(4))["late"]
            compare(args, path, rom, pads[:entry] + generated[:194], entry+194)


if __name__ == "__main__":
    main()
