# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare stock QuickNES to the castle loop instrumentation, per frame."""

import argparse
from collections import Counter
import ctypes as c
from pathlib import Path
import tempfile
from typing import NamedTuple

from check_castle_path import variants
from hop_search import PADS
from replay import read_movie, read_rom, replay


class Event(NamedTuple):
    pc: int
    x: int
    page: int
    col: int
    flag: int
    y: int
    state: int
    engine: int
    disabled: int
    high: int
    task: int
    live: int
    water: int
    offset: int
    cursor: int
    base: int


def streams(pads):
    second, third, far, retry = variants(pads)
    yield "original", pads[:17865], [6]
    yield "second", second, [6, 11]
    yield "third", third, [6, 16]
    yield "far", far, [6]
    yield "retry", retry, [6]
    yield "fall", pads[:16488] + [(129, 0)]*170, [6]
    for start in (16573, 16684):
        for mask in PADS:
            stream = third[:start] + [(mask, 0)]*40 + [(129, 0)]*200
            yield f"{start}-{mask}", stream, [6] if start == 16573 else [6, 16]


def check_history(events, guard):
    """Reconstruct the suffix of slot visits used by History in Lean."""
    target = {6: 18, 11: 42, 16: 78}[guard.page]
    start = 16*guard.page - 80
    pos = len(events)
    while pos and start <= 16*events[pos-1].page + events[pos-1].col < start+80:
        pos -= 1
    while pos < len(events) and events[pos].pc != 0x95d2:
        pos += 1
    if pos == len(events) or events[pos].cursor > target or events[pos].cursor % 2:
        raise ValueError(("missing decoder", guard))
    cursor, flag, rank = events[pos].cursor, 0, 0
    previous = None
    for e in events[pos:]:
        if e.cursor != cursor or e.flag != flag or e.base != 0xa3fc:
            raise ValueError(("history discontinuity", cursor, flag, e))
        if e.pc == 0x95d2:
            visit = 3*(16*e.page+e.col-start) + 3-e.x
            if e.x >= 3 or visit <= rank:
                raise ValueError(("repeated slot", rank, e))
            rank = visit
        elif e.pc == 0x95da:
            if not previous or previous.pc != 0x95d2:
                raise ValueError(("unmatched increment", e))
            flag += 1
        elif e.pc == 0x9589:
            if cursor == target and (not previous or previous.pc != 0x95dd
                                     or previous.offset != cursor+1 or previous.x != e.x):
                raise ValueError(("skipped target", e))
            cursor += 2
        previous = e
    if cursor <= target or (guard.cursor, guard.flag, guard.base) != (cursor, flag, 0xa3fc):
        raise ValueError(("guard history", cursor, flag, guard))


def inspect(label, tick, events, counts, loops, history, rom):
    def at(pc):
        return next((e for e in events if e.pc == pc), None)

    record = None
    for e in events:
        if e.pc == 0x959d:
            record = e
        if e.pc == 0x95d2 and e.base == 0xa3fc:
            if not record or (record.base, record.offset+1, record.flag, record.cursor) != (
                    e.base, e.offset, e.flag, e.cursor):
                raise ValueError(("record entry", tick, record, e))
            record = None
        if e.pc in (0x95d2, 0x95da, 0x95dd, 0x9589):
            if e.pc == 0x95dd and e.base == 0xa3fc:
                hit = rom[16+0x23fc+e.offset] & 127 == 75
                begin = history[-2 if hit else -1]
                if (begin.pc, begin.offset, begin.flag+hit) != (0x95d2, e.offset, e.flag):
                    raise ValueError(("decoder mismatch", tick, begin, e))
            history.append(e)
            print("record", label, tick, hex(e.pc), e.x, 16*e.page+e.col, e.offset, e.cursor, e.flag)
    bg = at(0xdc64)
    end = at(0xb15d)
    if bg and bg.engine == 8 and not bg.disabled:
        if not end:
            raise ValueError(("missing return", tick, events))
        if bg.high != 1 or bg.y >= 207:
            counts["early"] += 1
            if not at(0xdc97) or end.y != bg.y or end.state == 0:
                raise ValueError(("early exit", tick, events))
        else:
            counts["tiles"] += 1
            if not at(0xdc98) or end.y != (bg.y & 240 if at(0xdd4b) else bg.y):
                raise ValueError(("tile path", tick, events))
        if bg.y == 240:
            counts["y240"] += 1
            print("fall", label, tick, *bg, *end)

    first = at(0xc047)
    if not first or first.page not in (6, 11, 16) or first.col or not first.flag:
        return
    vacant = next((e for e in events if e.pc == 0xc047 and not e.live), None)
    guard = at(0xc0cc)
    if not vacant or vacant.task not in (0, 1, 5) or not guard or guard.x != vacant.x:
        raise ValueError(("missing guard", tick, events))
    if not bg or bg.engine != 8 or bg.disabled or not end:
        raise ValueError(("collision bypass", tick, events))
    if guard[2:7] != end[2:7] or not at(0xc11c) or (guard.y, guard.state) == (240, 0):
        raise ValueError(("missed rewind", tick, events))
    check_history(history, guard)
    history.clear()
    loops.append(guard.page)
    print("loop", label, tick, *guard, flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("stock", "traced", "rom", "movie"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    core = c.CDLL(str(args.traced.resolve()))
    count = c.c_uint.in_dll(core, "retro_loop_count")
    samples = ((c.c_uint * 16) * 512).in_dll(core, "retro_loop_samples")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for label, pads, expected in streams(read_movie(args.movie, rom)[2:]):
            reference = []
            counts = Counter()
            loops = []
            history = []

            frame_count = 0

            def capture(frame, ram):
                nonlocal frame_count
                frame_count += 1
                if count.value > len(samples) or bytes(ram) != reference[frame-1]:
                    raise ValueError(("trace mismatch or overflow", label, frame))
                if count.value:
                    inspect(label, frame, [Event(*r) for r in samples[:count.value]],
                            counts, loops, history, rom)
                count.value = 0

            for _ in replay(args.stock, path, rom, pads,
                            after_frame=lambda _, r: reference.append(bytes(r))):
                pass
            count.value = 0
            for _ in replay(args.traced, path, rom, pads, after_frame=capture):
                pass
            if len(reference) != len(pads) or frame_count != len(reference):
                raise ValueError(("truncated replay", label, len(reference), frame_count))
            if label == "fall" and counts["y240"] != 2:
                raise ValueError(("fall control", counts))
            if loops != expected:
                raise ValueError(("loops", label, loops, expected))
            print("total", label, len(reference), counts["early"], counts["tiles"],
                  counts["y240"], loops, flush=True)


if __name__ == "__main__":
    main()
