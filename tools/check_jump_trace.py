"""Check every QuickNES indirect JMP against the caller and cartridge bytes."""

import argparse
from collections import Counter
import ctypes as c
from pathlib import Path
import struct
import tempfile

from check_world_writes import restart_pads
from replay import read_movie, read_rom, replay


ENTRY, JMP = 0x8E04, 0x8E16
ROW = struct.Struct("@5I")


def compare(args, path, rom, pads, expected):
    core = c.CDLL(str(args.traced.resolve()))
    count = c.c_uint.in_dll(core, "retro_jump_count")
    events = (c.c_uint * (5 * 2048)).in_dll(core, "retro_jump_events")
    prg = rom[16:32784]
    callers = {0x8000+i for i in range(len(prg)-2) if prg[i:i+3] == b"\x20\x04\x8e"}
    if prg[0xE16:0xE19] != b"\x6c\x06\x00":
        raise ValueError("unexpected indirect jump instruction")
    reference = []
    for _ in replay(args.stock, path, rom, pads, after_frame=lambda _, r: reference.append(bytes(r))):
        pass
    count.value = 0
    frames = 0
    calls = Counter()
    pending = []
    source = None
    ids = Counter()
    outer = None
    changes = Counter()
    writes = Counter()

    def capture(frame, ram):
        nonlocal frames, source, outer
        frames += 1
        if count.value > 2048 or bytes(ram) != reference[frame-1]:
            raise ValueError(("trace mismatch or overflow", frame, count.value))
        for row in ROW.iter_unpack(memoryview(events)[:5*count.value]):
            pc, sp, reg, ret, dest = row
            if prg[pc-0x8000:pc-0x7FFE] == bytes((0x95, 0x16)):
                # STA $16,X. The last three fields here are X, old ID and A.
                if outer and outer[:2] == (frame, reg):
                    if ret != outer[3]:
                        raise ValueError(("unexplained change before store", frame, row, outer))
                    outer = (*outer[:3], dest, outer[4] + [(pc, ret, dest)])
                continue
            if pc in (0xC882, 0xC905):
                slot, enemy = reg, ret
                if pending or source or slot >= 6 or prg[pc-0x8000] != dest:
                    raise ValueError(("enemy routine", frame, row, source))
                if pc == 0xC882 and enemy < 79:
                    outer = (frame, slot, enemy, enemy, [])
                    source = (0xC88F, (sp-2) % 256, max(0, enemy-20))
                elif pc == 0xC905 and enemy < 63:
                    if not outer or outer[:2] != (frame, slot) or outer[2] > 20 or outer[3] != enemy:
                        raise ValueError(("unexplained nested ID", frame, row, outer))
                    for writer, old, new in outer[4]:
                        limit = {0xC99C: 0, 0xD9B9: 1, 0xE02D: 1}.get(writer, -1)
                        if new > limit:
                            raise ValueError(("unexpected nested writer", frame, outer))
                        writes[hex(writer), old, new] += 1
                        if args.verbose:
                            print(frame, "writer", hex(writer), slot, old, new)
                    if outer[2] != enemy:
                        changes[outer[2], enemy] += 1
                    outer = None
                    source = (0xC907, (sp-2) % 256, enemy)
                else:
                    raise ValueError(("enemy ID", frame, row))
                ids[pc, enemy] += 1
                if args.verbose:
                    print(frame, "enemy", hex(pc), slot, enemy)
                continue
            if not pending:
                if source or pc in (0xC88F, 0xC907):
                    if source != (pc, sp, reg):
                        raise ValueError(("enemy call", frame, source, row))
                    source = None
                if pc not in callers or ret != pc+2 or dest != ENTRY:
                    raise ValueError(("expected JSR", frame, row))
                pending.append(row)
                continue
            caller, stack, a, pointer, _ = pending[0]
            if len(pending) == 1:
                # The patch reads both bytes off the stack before the ASL.
                if row != (ENTRY, stack, a, pointer, 0x0A):
                    raise ValueError(("jump engine entry", frame, pending, row))
                pending.append(row)
                continue
            base = pointer-0x8000
            lo = (2*a+1) % 256
            hi = (2*a+2) % 256
            target = prg[base+lo] + 256*prg[base+hi]
            # Check the actual JMP destination and the pointer saved at $04.
            if row != (JMP, (stack+2) % 256, hi, pointer, target):
                raise ValueError(("indirect JMP", frame, pending, row, target))
            if caller == 0xC88F and dest != 0xC8E0:
                outer = None
            calls[caller, a, dest] += 1
            if args.verbose:
                print(frame, hex(caller), stack, a, hex(ret), hex(dest))
            pending.clear()
        count.value = 0

    for _ in replay(args.traced, path, rom, pads, after_frame=capture):
        pass
    if source or pending or sum(calls.values()) != expected or frames != len(reference) or frames != len(pads):
        raise ValueError(("incomplete trace", frames, pending, sum(calls.values()), expected))
    print("frames", frames, "indirect jumps", sum(calls.values()),
          "wrapped high bytes", sum(n for (_, a, _), n in calls.items() if a % 128 == 127))
    print("nested stores", sorted(writes.items()), "changes", sorted(changes.items()))
    for start in (0xC882, 0xC905):
        print(f"${start:04X} enemy IDs", sorted((e, n) for (pc, e), n in ids.items() if pc == start))
    for caller in sorted(callers):
        seen = [(a, n) for (pc, a, _), n in calls.items() if pc == caller]
        if seen:
            print(f"${caller:04X} count {sum(n for _, n in seen)} max A {max(a for a, _ in seen)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "traced", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--verbose", action="store_true",
                        help="print each frame, caller, SP, A, return word and destination")
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for movie, expected in ((args.happy, 151365), (args.maru, 150438)):
            print(movie)
            pads = read_movie(movie, rom)
            if pads[:2] != [(0, 0), (0, 0)]:
                raise ValueError("expected two neutral alignment rows")
            compare(args, path, rom, pads[2:], expected)
        happy = read_movie(args.happy, rom)[2:]
        for prefix, restart, two, expected in (
            (None, 3952, True, 16798),
            (happy, 8952, False, 84103),
            (happy, 10803, True, 90507),
        ):
            print("resume", restart)
            compare(args, path, rom, restart_pads(prefix, restart, two), expected)


if __name__ == "__main__":
    main()
