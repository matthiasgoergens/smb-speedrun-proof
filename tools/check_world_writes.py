"""Trace world bytes and check index bounds against full QuickNES replays."""

import argparse
import ctypes as c
from pathlib import Path
import struct
import tempfile

from replay import read_movie, read_rom, replay


WORLD = (0x75F, 0x766, 0x7FC, 0x7FD)
DIRECT = {0x8C, 0x8D, 0x8E, 0x0E, 0x2E, 0x4E, 0x6E, 0xCE, 0xEE}
BY_X = {0x9D, 0x1E, 0x3E, 0x5E, 0x7E, 0xDE, 0xFE}
ROW = struct.Struct("@9I")


def band(base):
    if not (base < 8192 and 0x660 <= base % 2048 <= 0x7FD):
        return None
    addr = base % 2048
    if addr < 0x700:
        return 99
    if addr < 0x780:
        return 7 if addr in (0x75A, 0x761) else 21
    if addr < 0x7D0:
        return 76
    return 37 if addr < 0x7DD else 31


def expected(warps, swaps=(), restart=None):
    """Expected frame, PC, opcode, base, index, value. Include no-op stores."""
    for index in (253, 252, 102, 95):
        yield 2, 0x90DC, 0x91, 0x700, index, 0
    for index in (102, 95):
        yield 4, 0x90DC, 0x91, 0x700, index, 0
    active = other = 0
    for frame, active in warps:
        yield frame, 0xDF26, 0x8C, 0x75F, 0, active
    for frame in swaps:
        active, other = other, active
        yield frame, 0x929E, 0x9D, 0x75A, 5, active
        yield frame, 0x92A2, 0x9D, 0x761, 5, other
    if restart:
        yield restart-55, 0x9254, 0x8D, 0x7FD, 0, active
        for index in (102, 95):
            yield restart-54, 0x90DC, 0x91, 0x700, index, 0
        yield restart, 0x830E, 0x8D, 0x75F, 0, active
        yield restart, 0x8311, 0x8D, 0x766, 0, active


def compare(args, path, rom, pads, expected_events):
    core = c.CDLL(str(args.traced.resolve()))
    count = c.c_uint.in_dll(core, "retro_world_count")
    samples = (c.c_uint * (9 * 8192)).in_dll(core, "retro_world_events")
    prg = rom[16:32784]
    reference = []
    for _ in replay(args.stock, path, rom, pads, after_frame=lambda _, r: reference.append(bytes(r))):
        pass
    if reference[0][0x7DC] != 255:
        raise ValueError(("unexpected cold-start score byte", reference[0][0x7DC]))
    count.value = 0
    frames = indirect = absolute = 0
    maxima = {}
    history = dict.fromkeys(WORLD, 255)
    events = []

    def capture(frame, ram):
        nonlocal frames, indirect, absolute
        frames += 1
        if count.value > 8192 or bytes(ram) != reference[frame-1]:
            raise ValueError(("trace mismatch or overflow", frame, count.value))
        for row in ROW.iter_unpack(memoryview(samples)[:9*count.value]):
            pc, op, x, y, a, addr, old, new, pointer = row
            if not 0x8000 <= pc <= 0xFFFD or prg[pc-0x8000] != op:
                raise ValueError(("fetch", frame, row))
            if op in (0x81, 0x91):
                indirect += 1
                base, index = pointer, y if op == 0x91 else 0
            else:
                absolute += 1
                base = prg[pc-0x7FFF] + 256 * prg[pc-0x7FFE]
                if op in BY_X or op == 0x99:
                    index = x if op in BY_X else y
                    limit = band(base)
                    if limit is not None:
                        maxima[limit] = max(maxima.get(limit, 0), index)
                        if index >= limit:
                            raise ValueError(("bound", frame, hex(pc), hex(base), index, limit))
                elif op in DIRECT:
                    index = 0
                else:
                    raise ValueError(("undocumented", frame, row))
            if (base+index) % 65536 != addr:
                raise ValueError(("unexpected address", frame, row, base, index))
            physical = addr % 2048
            if addr >= 8192 or physical not in WORLD:
                continue
            if history[physical] != old:
                raise ValueError(("unexplained change", frame, row))
            history[physical] = new
            events.append((frame, pc, op, base, index, new))
            print(f"frame {frame} PC ${pc:04X} op ${op:02X} base ${base:04X} "
                  f"index {index} X {x} Y {y} A {a} addr ${addr:04X} {old} -> {new}", flush=True)
        count.value = 0
        for addr in WORLD:
            if history[addr] != ram[addr]:
                raise ValueError(("untraced write", frame, hex(addr)))
    for _ in replay(args.traced, path, rom, pads, after_frame=capture):
        pass
    if frames != len(reference) or len(reference) != len(pads):
        raise ValueError(("incomplete trace", frames))
    print("frames", frames, "absolute", absolute, "indirect", indirect,
          "maxima by exclusive bound", maxima, "world writes", len(events))
    wanted = list(expected_events)
    if events != wanted:
        raise ValueError(("world writes", events, wanted))


def restart_pads(movie, restart, two):
    """Replay the A+Start cases in continue_samples.py through 200 more frames."""
    pads = [(0, 0)] * (restart+200)
    if two:
        pads[31] = (4, 0)  # Select two players.
    if movie is None:
        cut = 194
    else:
        cut = 3812
        pads[194:cut] = movie[194:cut]
    pads[33] = (8, 0)
    pads[cut:restart-55] = [(129, 129)] * (restart-55-cut)
    pads[restart-1] = (264, 0)
    return pads


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "traced", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for movie, first, second in ((args.happy, 3764, 7721), (args.maru, 3767, 7724)):
            print(movie)
            pads = read_movie(movie, rom)
            if pads[:2] != [(0, 0), (0, 0)]:
                raise ValueError("expected two neutral alignment rows")
            compare(args, path, rom, pads[2:], expected([(first, 3), (second, 7)]))
        happy = read_movie(args.happy, rom)[2:]
        for prefix, restart, swaps in (
            (None, 3952, [535, 1038, 1543, 2046, 2970]),
            (happy, 8952, []),
            (happy, 10803, [5869, 6378, 7645, 8142, 9821]),
        ):
            print("resume", restart)
            pads = restart_pads(prefix, restart, bool(swaps))
            compare(args, path, rom, pads, expected([(3764, 3)] if prefix else [], swaps, restart))


if __name__ == "__main__":
    main()
