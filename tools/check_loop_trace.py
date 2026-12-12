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
    queue: int
    frenzy: int
    enemy: int
    occupied: int
    edge: int
    credit: int
    control: int
    acc: int
    zp0: int
    indirect_y: int
    object_page: int
    page_selected: int
    catching_up: int
    zero_timer: int
    skipped: int
    slot: int


def streams(pads):
    second, third, far, retry = variants(pads)
    yield "original", pads[:17865], [6]
    yield "axe-left", pads[:17755] + [(64, 0)]*110, [6]
    yield "axe-run", pads[:17760] + [(129, 0)]*105, [6]
    yield "second", second, [6, 11]
    yield "third", third, [6, 16]
    # Run back to the page 16 guard a second time after its four-page reset.
    repeat = (third + [(129, 0)]*93 + [(385, 0)]*26 + [(129, 0)]*29
              + [(385, 0)]*22 + [(129, 0)]*33 + third[16450:] + [(129, 0)]*2)
    yield "repeat", repeat, [6, 16, 16]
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


class Camera:
    """Check each CastleMeter transition from load through exit."""

    def __init__(self):
        self.prev = None
        self.delay = self.frames = self.calls = self.rewinds = 0
        self.charges = self.max_charges = self.resets = self.erasures = 0
        self.max_delay = self.max_lag = self.max_scroll = self.peak_credit = 0

    def observe(self, frame, ram, events):
        if ram[0x772] != 3 or ram[0xe7] != 0xfc or ram[0xe8] != 0xa3:
            self.prev = None
            return
        e = ram[0x71a]*256 + ram[0x71c]
        c = ram[0x725]*16 + ram[0x726]
        r, t = ram[0x73d], ram[0x71f]
        gates = [ev for ev in events if ev.pc == 0xaf6f]
        if self.prev is None:
            if r or t or e+384 != 16*c:
                raise ValueError(("parser load", frame, e, c, r, t))
            self.prev = (e, c, r, t)
            self.delay = self.charges = 0
        left, col, rem, task = self.prev
        if any(ev.pc == 0xc11c for ev in events):
            self.rewinds += 1
            left -= 1024
            col -= 64
        d = e-left
        if not 0 <= d <= 4 or len(gates) > 1:
            raise ValueError(("scroll", frame, d, gates))
        keys = [ev.pc for ev in events if ev.pc in (0x80c6, 0x80de, 0xaf6f)]
        if any(ev.control for ev in events if ev.pc == 0x80de):
            raise ValueError(("queue reset", frame))
        self.erasures += sum(ev.pc == 0x8a5d for ev in events)
        if keys == [0x80c6, 0x80de, 0xaf6f] and gates[0].control == 0:
            self.resets += 1
        elif d:
            self.charges += 1
            self.max_charges = max(self.max_charges, self.charges)
            if self.charges > 21:
                raise ValueError(("missing reset or gate", frame, keys))
        rem += d
        self.delay += d
        if gates:
            self.calls += 1
            g = gates[0]
            if (g.edge, g.page*16+g.col, g.credit, g.task) != (e, col, rem, task):
                raise ValueError(("gate entry", frame, self.prev, g))
            if g.control != 6:
                if not task and rem < 32:
                    self.delay = 0
                else:
                    self.delay = max(0, self.delay-4)
                    if not task:
                        rem -= 32
                        task = 8
                    task -= 1
                    col += task % 4 == 0
        if self.delay > 84 or (col, rem, task) != (c, r, t):
            raise ValueError(("parser step", frame, col, rem, task, c, r, t, self.delay))
        if e+384 != 16*c+r+16*((t+3)//4) or r+4*t > 31+self.delay:
            raise ValueError(("balance", frame, e, c, r, t, self.delay))
        self.prev = (e, c, r, t)
        self.frames += 1
        self.max_scroll = max(self.max_scroll, d)
        self.max_delay = max(self.max_delay, self.delay)
        self.max_lag = max(self.max_lag, e+384-16*c)
        self.peak_credit = max(self.peak_credit, r)


def camera_controls():
    # Saturate the bound with a clean 31-pixel approach and three tasks,
    # then interleave missing gates and secondary queue selections.
    r = bytearray(2048)
    r[0x772], r[0xe7], r[0xe8], r[0x725], r[0x726] = 3, 0xfc, 0xa3, 1, 8
    camera = Camera()
    camera.observe(0, r, [])
    reset = Event(*([0]*len(Event._fields)))._replace(pc=0x80c6)
    for frame, edge in enumerate([4, 8, 12, 16, 20, 24, 28, 31, *range(35, 132, 4)], 1):
        held = edge > 43
        gate = reset._replace(pc=0xaf6f, page=1, col=8, edge=edge, credit=edge if edge <= 35 else edge-32,
                              task=r[0x71f], control=6 if held else 0)
        events = [reset, reset._replace(pc=0x80de), gate]
        if held and frame % 2:
            events = []
        r[0x71c], r[0x73d] = edge, edge if edge < 32 else edge-32
        r[0x71f] = 0 if edge < 32 else max(5, 7-(edge-35)//4)
        try:
            camera.observe(frame, r, events)
        except ValueError as err:
            if edge != 131 or err.args[0][0] != "missing reset or gate":
                raise
            break
    else:
        raise ValueError("accepted a 22nd scrolling exception")
    if (camera.max_delay, camera.max_lag) != (84, 127):
        raise ValueError(("stall boundary", vars(camera)))


class SlotTrace:
    """Watch the page 12 entrance through the first rewind or exit."""

    def __init__(self):
        self.plants = set()
        self.launched = False
        self.finished = False
        self.sweep = []
        self.sweeps = self.full_lower = self.fish = 0

    def observe(self, e):
        col = e.page*16 + e.col
        if self.finished or e.base != 0xa3fc or not 192 <= col <= 256:
            return
        if not self.plants and e.pc != 0x9917:
            return
        if e.pc == 0xc11c:
            self.finished = True
            return
        if e.occupied & 32:
            raise ValueError(("sixth slot live", e))
        if not self.launched and e.occupied.bit_count() > len(self.plants):
            raise ValueError(("pre-launch population", e))
        if e.pc == 0x9917:
            if col not in (195, 204, 212, 228) or col in self.plants or e.x >= 5:
                raise ValueError(("plant", e))
            self.plants.add(col)
        elif e.pc == 0xc138:
            if e.queue == 20 and not self.launched:
                if e.x > e.occupied.bit_count() or e.occupied & ((1 << e.x)-1) != (1 << e.x)-1:
                    raise ValueError(("queue passed free slot", e))
                self.launched = True
            elif e.queue != 24:
                raise ValueError(("unexpected queue entry", e))
        elif e.pc == 0xc20c:
            raise ValueError(("ordinary spawn in turnaround", e))
        elif e.pc == 0xc540 and (not self.launched or e.x >= 4):
            raise ValueError(("fish", e))
        elif e.pc == 0xc4a8 and e.x == 5:
            self.fish += 1
        elif e.pc == 0xc047:
            self.sweep.append(e.x)
            if e.x == 5 and e.occupied == 31:
                self.full_lower += 1
        elif e.pc == 0xaf10:
            if self.sweep != list(range(6)):
                raise ValueError(("incomplete sweep", self.sweep, e))
            self.sweeps += 1
            self.sweep.clear()


class ObjectPages:
    """Compare prepared pairs with WorldThree.columns on the dry stream."""

    def __init__(self, rom):
        self.expected = {}
        data = rom[16+0x23fc:16+0x23fc+111]
        page = 0
        for offset in range(0, len(data)-1, 2):
            a, b = data[offset:offset+2]
            if a == 0xfd:
                break
            select = a % 16 == 13 and b < 64
            if b >= 128:
                page = (page+1) % 256
            elif select:
                page = b % 32
            self.expected[offset] = (page, int(b >= 128 or select))
        self.cursor = self.reads = self.advances = 0
        self.rewinds = []
        self.visits = Counter()
        self.zero = []

    def observe(self, label, frame, events):
        pending = None
        compare = returned = None
        for e in events:
            if e.base != 0xa3fc:
                continue
            if e.pc == 0x9588 and returned:
                if returned.col != e.col or e.page != 15 or e.skipped or e.catching_up:
                    raise ValueError(("slot zero return", frame, returned, e))
                self.zero.append((e.col, returned.zero_timer))
                returned = None
            if e.pc == 0x955d and e.cursor >= 80 and not e.catching_up:
                if (compare or e.cursor != self.cursor
                        or (e.object_page, e.page_selected) != self.expected.get(e.cursor)):
                    raise ValueError(("page comparison", frame, compare, e))
                compare = e
                continue
            if e.pc == 0x9571 and compare:
                # The normal decoder may advance or wait on an equal page.
                diff = compare.object_page - compare.page
                if (e.cursor not in (compare.cursor, compare.cursor+2)
                        or (diff and (e.cursor != compare.cursor) != (diff < 0))):
                    raise ValueError(("page decision", frame, compare, e))
                if compare.page == 15:
                    self.visits[compare.cursor, compare.object_page] += 1
                    if not compare.slot:
                        if (returned or e.slot or compare.skipped or e.skipped
                                or compare.zero_timer < 128 or diff < 0):
                            raise ValueError(("slot zero comparison", frame, compare, e))
                        returned = compare
                compare = None
                continue
            if e.pc not in (0x961d, 0x9589, 0x9594, 0xc08c, 0xc0cb):
                continue
            state = (e.page, e.cursor, e.object_page, e.page_selected)
            if pending:
                if (e.pc, state) != pending:
                    raise ValueError(("object return", frame, pending, e))
                self.cursor = e.cursor
                pending = None
                if e.pc == 0xc0cb:
                    self.visits.clear()
                    self.zero.clear()
            elif e.pc == 0xc08c:
                if e.page == 16:
                    print("slot-zero", label, frame, self.zero)
                    if [col for col, _ in self.zero] != list(range(16)):
                        raise ValueError(("slot zero coverage", frame, self.zero))
                    print("page-visits", label, frame, self.visits.total(), dict(self.visits))
                    if self.visits.total() < 4:
                        raise ValueError(("short page history", frame, self.visits))
                reset = {6: (34, 6, 1, 10), 11: (60, 11, 0, 38), 16: (86, 16, 1, 64)}
                if (e.page not in reset or state[1:] != reset[e.page][:3]
                        or e.cursor != self.cursor or e.col):
                    raise ValueError(("object rewind", frame, e))
                target = (e.page-4, reset[e.page][3], e.object_page-4, 0)
                pending = (0xc0cb, target)
                self.rewinds.append(e.page)
                print("object-reset", label, frame, *state, *target)
            elif e.pc in (0x961d, 0x9589):
                if e.cursor == 0 and e.pc == 0x9589 and not e.col:
                    self.cursor = 0
                    self.visits.clear()
                    self.zero.clear()
                if e.cursor != self.cursor or state[2:] != self.expected.get(e.cursor):
                    raise ValueError(("object page", frame, self.cursor, self.expected.get(e.cursor), e))
                if e.pc == 0x9589:
                    pending = (0x9594, (e.page, e.cursor+2, e.object_page, 0))
                    self.advances += 1
                else:
                    self.reads += 1
            else:
                raise ValueError(("unmatched object return", frame, e))
        if pending or compare or returned:
            raise ValueError(("missing object return", frame, pending, compare, returned))


class AxeTrace:
    """Check the draw and collision sequences on these particular paths."""

    def __init__(self):
        self.draw = self.hit = None

    def observe(self, frame, ram, events):
        if (ram[0x75f], ram[0x75c]) != (7, 3):
            return
        # The patched CPU filters the staging store, buffer store and
        # buffer read to $C5. Include its object decoder and comparison.
        draw = [e for e in events if e.pc in (0x9a09, 0x9b9d, 0x94f7)
                or (e.pc == 0x95d2 and e.base == 0xa3fc and e.offset == 105)]
        if draw:
            if (self.draw or [e.pc for e in draw] != [0x95d2, 0x9a09, 0x9b9d, 0x94f7]
                    or any(e.base != 0xa3fc or e.page*16+e.col != 301 for e in draw)):
                raise ValueError(("axe record", frame, draw))
            record, start, stage, store = draw
            if (record.cursor, start.zp0, stage.x, stage.acc, store.x, store.acc,
                    store.indirect_y) != (104, 2, 6, 197, 6, 197, 0x56d):
                raise ValueError(("axe draw", frame, draw))
            self.draw = frame
        hit = [e for e in events if e.pc in (0xe41d, 0xde0e, 0xde18)
               or (e.pc == 0xdd26 and e.acc == 197)]
        if hit:
            if (not self.draw or self.hit or [e.pc for e in hit] != [0xe41d, 0xdd26, 0xde0e, 0xde18]
                    or (hit[0].indirect_y, hit[0].acc, ram[0x770], ram[0x772]) != (0x56d, 197, 2, 0)):
                raise ValueError(("axe collision", frame, hit))
            self.hit = frame
        cells = [0x500+i for i, value in enumerate(ram[0x500:0x6a0]) if value == 197]
        if cells != ([0x56d] if self.draw and not self.hit else []):
            raise ValueError(("axe buffer", frame, cells))


def inspect(label, tick, events, counts, loops, history, rom, slots):
    def at(pc):
        return next((e for e in events if e.pc == pc), None)

    record = None
    for e in events:
        slots.observe(e)
        if e.base == 0xa3fc and e.page < 12:
            if e.pc == 0xc047:
                counts["dispatch"] += 1
                if e.occupied & 32 or e.queue or e.frenzy:
                    raise ValueError(("early slot", tick, e))
            if e.pc in (0xc583, 0xbc64, 0xb924, 0xba09):
                raise ValueError(("unexpected allocation", tick, e))
            if e.pc in (0xc20c, 0xc77a, 0x9917):
                if e.x >= 5:
                    raise ValueError(("early allocation", tick, e))
                counts[hex(e.pc)] += 1
            if e.pc in (0xc163, 0xc164) and e.x == 5:
                if e.enemy >= 57:
                    raise ValueError(("bad enemy cursor", tick, e))
                row = rom[16+0x1e1f+e.enemy] & 15
                if (e.pc == 0xc164) != (row == 14):
                    raise ValueError(("slot filter", tick, e))
                counts[hex(e.pc)] += 1
        if e.base == 0xa3fc and 12 <= e.page <= 16 and e.pc in (
                0xc138, 0xc20c, 0xc540, 0x9917, 0x973c, 0xc7ce, 0xc11c):
            print("slot", label, tick, hex(e.pc), e.x, 16*e.page+e.col,
                  e.queue, e.frenzy, e.enemy, e.occupied)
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
    camera_controls()
    rom = read_rom(args.rom)
    core = c.CDLL(str(args.traced.resolve()))
    count = c.c_uint.in_dll(core, "retro_loop_count")
    samples = ((c.c_uint * len(Event._fields)) * 512).in_dll(core, "retro_loop_samples")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for label, pads, expected in streams(read_movie(args.movie, rom)[2:]):
            reference = []
            counts = Counter()
            loops = []
            history = []
            slots = SlotTrace()
            camera = Camera()
            axe = AxeTrace()
            pages = ObjectPages(rom)

            frame_count = 0

            def capture(frame, ram):
                nonlocal frame_count
                frame_count += 1
                if count.value > len(samples) or bytes(ram) != reference[frame-1]:
                    raise ValueError(("trace mismatch or overflow", label, frame))
                events = [Event(*r) for r in samples[:count.value]]
                axe.observe(frame, ram, events)
                pages.observe(label, frame, events)
                camera.observe(frame, ram, events)
                if events:
                    inspect(label, frame, events,
                            counts, loops, history, rom, slots)
                count.value = 0

            for _ in replay(args.stock, path, rom, pads,
                            after_frame=lambda _, r: reference.append(bytes(r))):
                pass
            count.value = 0
            for _ in replay(args.traced, path, rom, pads, after_frame=capture):
                pass
            if len(reference) != len(pads) or frame_count != len(reference):
                raise ValueError(("truncated replay", label, len(reference), frame_count))
            if not camera.calls or camera.rewinds != len(loops):
                raise ValueError(("camera coverage", label, vars(camera)))
            if not pages.reads or not pages.advances or pages.rewinds != expected:
                raise ValueError(("object coverage", label, vars(pages)))
            print("object-pages", label, pages.reads, pages.advances)
            expected_draw = 17771 if label in ("original", "axe-run") else None
            expected_hit = 17865 if label == "original" else None
            if (axe.draw, axe.hit) != (expected_draw, expected_hit):
                raise ValueError(("axe coverage", label, vars(axe)))
            print("axe", label, axe.draw, axe.hit)
            print("resets", label, camera.resets, camera.erasures, camera.max_charges)
            print("camera", label, camera.frames, camera.calls, camera.rewinds,
                  camera.max_scroll, camera.max_delay, camera.max_lag, camera.peak_credit)
            if label == "fall" and counts["y240"] != 2:
                raise ValueError(("fall control", counts))
            if slots.launched != (label != "second") or slots.finished != (16 in expected):
                raise ValueError(("slot coverage", label, vars(slots)))
            print("early", label, counts["dispatch"], counts["0xc20c"], counts["0xc77a"],
                  counts["0x9917"], counts["0xc163"], counts["0xc164"])
            print("sweeps", label, slots.sweeps, slots.full_lower, slots.fish)
            if loops != expected:
                raise ValueError(("loops", label, loops, expected))
            print("total", label, len(reference), counts["early"], counts["tiles"],
                  counts["y240"], loops, flush=True)


if __name__ == "__main__":
    main()
