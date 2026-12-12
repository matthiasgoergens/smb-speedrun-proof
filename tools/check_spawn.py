"""Audit invisible Warp Zone trigger spawns against instruction-level QuickNES events."""

import argparse
from collections import Counter
import ctypes as c
import hashlib
from pathlib import Path
import sys
import tempfile

from check_warp import CONTROL, PADS, PRG_DIGEST, area_streams, streams
from replay import read_movie, read_rom, replay


def verify(events, enemies):
    """Every observed change inside one room load must be explained."""
    events = iter(events)
    counts = Counter()
    cursor = live = value = 0
    counts["load"] = 1

    def expect(pc, state):
        row = next(events, None)
        if row is None or row[1] != pc or row[4:7] != state:
            raise ValueError(("expected", hex(pc), state, row))

    expect(0x9c41, (0, 0, 0))
    for row in events:
        frame, pc, _, slot, offset, mask, control, lock = row
        if pc == 0xb7b2:
            if (live != 1 << slot or lock or
                    (offset, mask, control) != (cursor, live, (value+1) % 256)):
                raise ValueError(("activation", row))
            value = control
            expect(0xc99a, (cursor, 0, value))
            live = 0
            counts["fire"] += 1
        elif pc == 0x9702:
            if (offset, mask, control) != (cursor, live, 4):
                raise ValueError(("text", row))
            value = control
            counts["text"] += 1
        elif pc == 0x90dc and frame >= CONTROL:
            # Room reset clears the cursor before changing the data pointer.
            if offset or mask != live or control != value:
                raise ValueError(("reset", row))
            if value:
                expect(0x90dc, (0, 0, 0))
            counts["reset"] += 1
            later = next(events, None)
            if later is None:
                break
            if later[1] != 0x9c41 or any(later[4:7]):
                raise ValueError(("post-reset", later))
            cursor = live = value = 0
            counts["load"] += 1
        else:
            a = enemies[cursor]
            if a == 255:
                raise ValueError(("unexpected event at terminator", row))
            b = enemies[cursor+1]
            if pc == 0xc20c:
                if (live or slot >= 6 or a % 16 == 14 or b % 64 != 52 or
                        (offset, mask, control) != (cursor, 1 << slot, value)):
                    raise ValueError(("spawn", row))
                live = mask
                counts["spawn"] += 1
                expect(0xc25e, (cursor+1, live, value))
                expect(0xc261, (cursor+2, live, value))
                cursor += 2
                continue
            if (offset, mask, control) != (cursor+1, live, value):
                raise ValueError(("cursor", row))
            if a % 16 == 14 and pc == 0xc25b:
                expect(0xc25e, (cursor+2, live, value))
                expect(0xc261, (cursor+3, live, value))
                cursor += 3
                counts["transfer"] += 1
            elif a % 16 == 15 and pc == 0xc19f:
                expect(0xc1a2, (cursor+2, live, value))
                cursor += 2
                counts["page"] += 1
            elif a % 16 != 14 and pc == 0xc25e:
                expect(0xc261, (cursor+2, live, value))
                cursor += 2
                counts["ordinary"] += 1
            else:
                raise ValueError(("unaligned record", row))
    return counts


def controls(events, enemies):
    fire = next(i for i, row in enumerate(events) if row[1] == 0xb7b2)
    # Remove the erase, repeat the activation, rewind the cursor, or
    # disguise the warp record as a row-14 transfer.
    wrong = enemies.copy()
    wrong[events[fire][4]-2] = 14
    for rows, data in (
            (events[:fire+1]+events[fire+2:], enemies),
            (events[:fire+2]+events[fire:], enemies),
            (events[:fire]+events[1:], enemies),
            (events, wrong)):
        try:
            verify(rows, data)
        except ValueError:
            continue
        raise ValueError("accepted invalid trace")


def trials(pads, maru):
    yield from streams(pads, maru)
    for tick in (850, 950):
        start = CONTROL+tick
        for mask in PADS:
            yield f"{tick}-{mask}", pads[:start] + [(mask, 0)]*45 + [(129, 0)]*(1340-tick-45)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "traced", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected World NTSC")
    enemies = area_streams(prg)[2]["enemies"]
    core = c.CDLL(str(args.traced.resolve()))
    count = c.c_uint.in_dll(core, "retro_warp_count")
    samples = ((c.c_uint * 7) * 512).in_dll(core, "retro_warp_samples")
    totals = Counter()
    print("movie label tick previousPC currentPC X cursor mask control lock")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for movie in (args.happy, args.maru):
            for label, pads in trials(read_movie(movie, rom)[2:], movie == args.maru):
                pads = pads[:CONTROL+1340]
                reference = []
                events = []

                def capture(frame, ram):
                    if bytes(ram) != reference[frame-1] or count.value > len(samples):
                        raise ValueError(("trace overflow or mismatch", movie, label, frame))
                    for row in samples[:count.value]:
                        events.append((frame, *row))
                        print(movie.name, label, frame-CONTROL, *row)
                    count.value = 0
                    totals["frames"] += 1

                count.value = 0
                for _ in replay(args.stock, path, rom, pads,
                                after_frame=lambda f, r: reference.append(bytes(r))):
                    pass
                for _ in replay(args.traced, path, rom, pads, after_frame=capture):
                    pass
                counts = verify(events, enemies)
                if label == "original":
                    controls(events, enemies)
                totals.update(counts)
                totals["streams"] += 1
                print(movie.name, label, counts, file=sys.stderr)
    print(totals, file=sys.stderr)
    if totals["streams"] != 131 or totals["frames"] != 131*(CONTROL+1340):
        raise ValueError("incomplete replay coverage")


if __name__ == "__main__":
    main()
