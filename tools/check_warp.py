"""Check the NTSC warp layouts in Lean, then trace the parser in QuickNES."""

import argparse
from collections import Counter
import hashlib
from pathlib import Path
import subprocess
import sys
import tempfile

from check_turn import CONTROL
from hop_search import PADS
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay
from wall_sweep import edits


def area_streams(prg):
    """Read all four area types using their two PRG pointer tables."""
    def pointer(base, area):
        index = prg[base + area//32] + area%32
        if index >= 34:
            raise ValueError(("pointer index", area))
        low = base + 4 + index
        address = prg[low] + 256*prg[low+34]
        if not 0x9d70 <= address < 0xaf00:
            raise ValueError(("area address", area))
        return address - 0x8000

    def stream(start, stop):
        i = start
        while i < start+256 and prg[i] != stop:
            i += 3 if stop == 0xff and prg[i] % 16 == 14 else 2
        if i >= start+256:
            raise ValueError(("unterminated stream", start))
        return list(prg[start:i+1])

    areas = [32*t + i for t, count in enumerate((3, 22, 3, 6)) for i in range(count)]
    offsets = list(prg[0x1cb4:0x1cbc]) + [36]
    if offsets[0] != 0 or any(b-a not in (4, 5) for a, b in zip(offsets, offsets[1:])):
        raise ValueError("world offsets")
    starts = [(w+1, prg[0x1cbc+i] % 128) for w in range(8)
              for i in range(offsets[w], offsets[w+1])]
    if any(area not in areas for _, area in starts):
        raise ValueError("unknown starting room")
    rooms = {}
    catalogue = []
    for area in areas:
        objects = stream(pointer(0x1d28, area)+2, 0xfd)
        enemies = stream(pointer(0x1ce0, area), 0xff)
        catalogue.append(f"decode {area} {objects} {enemies}")
        if area == 0x40:
            rooms.update(objects=objects, enemies=enemies)
        elif area == 0x41:
            rooms.update(under=objects, under_enemies=enemies)
        elif area == 0x2f:
            rooms.update(ground=objects, ground_enemies=enemies)
    return starts, ",\n  ".join(catalogue), rooms


def record_proof(rooms):
    """Split the kernel checks at aligned offsets to bound peak memory."""
    lines = []
    for base, key in ((0xac37, "enemies"), (0xacda, "under_enemies"), (0xa9d0, "ground_enemies")):
        data = rooms[key]
        i = 0
        joins = []
        while True:
            name = f"record_{base:x}_{i}"
            if data[i] == 255:
                result = "none"
                joins.append(f"  exact EnemyHead.terminator {name}")
            else:
                triple = data[i] % 16 == 14
                stride = 3 if triple else 2
                trigger = not triple and data[i+1] % 64 == 52
                result = f"some ({stride},{str(trigger).lower()})"
                join = "transfer" if triple else "pair"
                joins.extend([f"  apply EnemyHead.{join}", "  · decide", f"  · exact {name}"])
            lines.extend(["set_option maxRecDepth 16384 in", "set_option maxHeartbeats 4000000 in",
                          f"private theorem {name} : reader {base} {i} = {result} := by decide +kernel"])
            if data[i] == 255:
                break
            i += stride
        lines.extend([f"private theorem scan_{base:x} :",
                      f"    WarpRecord.checked (reader {base}) 0 {data} = true := by", *joins])
    return "\n".join(lines)


def generate(prg):
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    starts, catalogue, rooms = area_streams(prg)
    for name, obj, base in (("firstWindow", "objects", 0x2c37),
                            ("fourthWindow", "under", 0x2cda),
                            ("groundWindow", "ground", 0x29d0)):
        if list(prg[base:base+len(rooms[obj])]) != rooms[obj]:
            raise ValueError(("object window", name))
        rooms[name] = list(prg[base:base+256])
    numbers = list(prg[0x7f2:0x801])
    earlier = rooms["objects"].copy()
    earlier[-3] -= 32  # Move the last command two columns left.
    template = Path(__file__).with_name("warp-gate.lean.in").read_text()
    template = template.replace("{headerProof}", Path(__file__).with_name("warp-load.lean.in").read_text())
    template = template.replace("{pipeScrollProof}", Path(__file__).with_name("pipe-scroll.lean.in").read_text())
    return template.format(
        scrollBytes=list(prg[0x2f93:0x2fe2]), pipeBytes=list(prg[0x31e5:0x3206]),
        travelBytes=list(prg[0x3f09:0x3f4d]), groundBytes=list(prg[0x3366:0x336c]),
        airBytes=list(prg[0x33b3:0x33b9]),
        loadCode=list(prg[0xfe4:0x1061]), clearCode=list(prg[0x10cc:0x10e7]),
        pageCode=list(prg[0x3038:0x304a]),
        headerCode=list(prg[0x1c09:0x1d70]),
        firstHeader=list(prg[0x2c35:0x2c37]), fourthHeader=list(prg[0x2cd8:0x2cda]),
        upperHeader=list(prg[0x29ce:0x29d0]),
        recordProof=record_proof(rooms),
        code=list(prg[0x5f0c:0x5f29]), numbers=numbers,
        earlier=earlier, starts=starts, catalogue=catalogue,
        save=list(prg[0x3d02:0x3d0f]),
        restore=list(prg[0x3ee2:0x3ef6]),
        draw=list(prg[0x18dd:0x1930]),
        rows=list(prg[0x14d6:0x1508]),
        gate=list(prg[0x2f6f:0x2f93]),
        column=list(prg[0x12db:0x12f7]),
        text=list(prg[0x16f2:0x1705]),
        victoryCode=list(prg[0x461:0x49f]),
        parserCode=list(prg[0x412f:0x426c]),
        ordinary=list(prg[0x42f1:0x436b]), group=list(prg[0x471b:0x4784]),
        platforms=list(prg[0x482b:0x4881]),
        groupExit=list(prg[0x4784:0x4787]),
        queueCode=list(prg[0x1720:0x1820]),
        enemyData=list(prg[0x1ffa:0x2133]),
        loopCode=list(prg[0x15d2:0x15dd]),
        loopGuard=list(prg[0x406b:0x40e3]),
        castleLoop=prg[0x2212+51],
        jump=list(prg[0xe04:0xe19]),
        fire=list(prg[0x37a3:0x37b8]),
        erase=list(prg[0x4998:0x49b0]),
        init=list(prg[0x4208:0x42f1]),
        dispatch=list(prg[0x488f:0x48d6]), **rooms)


def prove(rom, directory):
    source = directory / "Gate.lean"
    source.write_text(generate(rom[16:32784]))
    result = subprocess.run(
        ["nice", "ionice", "-c", "3", "lake", "env", "lean", str(source)],
        text=True, stdout=subprocess.PIPE,
    )
    print(result.stdout, file=sys.stderr, end="")
    result.check_returncode()
    for name in ("fromCode", "four", "gateCredit", "colAdvance", "contact", "drawLip", "stage",
                 "saveCell", "restoreCell", "warpLookup", "textWrite", "allWarps", "storedHop", "activation", "advance", "initialise", "spawnHop", "dispatch34",
                 "noFirstLoop", "loopSafe", "recordScan", "exitCode", "stallControl", "oneActivation", "rewindControl", "cursorHop",
                 "pipeCrosses", "pipeWaits", "pipeBuild", "PipeProof.pipePrice",
                 "headAt", "headTrigger", "cpuHead", "headerPair",
                 "startClear", "shortClear", "preparePair", "loadedPair", "finishPair", "loadedHead",
                 "groupCode", "memberCode", "beforeFlag", "ordinarySafe", "ordinaryStep",
                 "queueWrite", "queueEmpty", "queueRead", "fallback",
                 "victory", "storeSound", "storeOptimal", "storeSearch", "storeClocks", "storePrices"):
        expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in result.stdout.splitlines():
            raise ValueError(f"missing warp proof for {name}")


def sample(r):
    return (r[0x71a]*256+r[0x71c], r[0x73d], 16*r[0x725]+r[0x726],
            r[0x71f], r[0x723], r[0x6d6], r[0x72c])


def check_lips(r):
    """Every possible foot row, including stale columns from earlier pages."""
    data = bytes(r)[0x500:0x6a0]
    i = data.find(b"\x10")
    while i >= 0:
        col = (16 if i >= 208 else 0) + i%16
        if col not in (7, 18, 22, 26):
            raise ValueError(("unexpected pipe lip", col, i, r[0x725], r[0x726]))
        i = data.find(b"\x10", i+1)


def check_meter(prev, row):
    edge, rem, col, task = row[:4]
    old, credit, column, count = prev[:4]
    if edge < old:
        raise ValueError("screen origin decreased")
    balance = (credit+edge-old) % 256
    event = "stall"
    if task != count:
        if task != (count-1) % 8:
            raise ValueError("task order")
        if not count:
            if not 32 <= balance < 160:
                raise ValueError("unpaid batch")
            balance -= 32
        if task % 4 == 0:
            column += 1
        event = "core" if task in (7, 3) else "tick"
    if (rem, col) != (balance, column):
        raise ValueError("scroll accounting")
    return event


def check(prev, row):
    event = check_meter(prev, row)
    _, _, col, _, lock, value, offset = row
    locked, ctrl = prev[4:6]
    if (lock, value) == (locked, ctrl):
        return event
    if locked == 1 and (lock, value) == (0, ctrl+1):
        return "bump"
    if event == "core" and lock == 1-locked:
        if (col, offset, value) == (178, 150, ctrl):
            return "toggle"
        if (col, offset, value) == (198, 160, 4):
            return "write"
    raise ValueError("unrecognised lock or warp write")


def streams(pads, maru):
    yield "original", pads
    if maru:
        fork = 1072
        suffix = next(s for label, _, s in edits(pads, fork, "early")
                      if label == (1179, 15, 1224))
        yield "retimed", pads[:CONTROL+fork]+suffix
    for tick in (1000, 1185):
        start = CONTROL+tick
        for mask in PADS:
            yield f"{tick}-{mask}", pads[:start] + [(mask, 0)]*45 + [(129, 0)]*(1340-tick-45)


def run(core, path, rom, movie, maru):
    counts = Counter()
    for label, pads in streams(read_movie(movie, rom)[2:], maru):
        prev = None
        events = []
        entered = False
        fell = False
        retired = False

        def capture(frame, r):
            nonlocal prev, entered, fell, retired
            if frame < CONTROL or entered:
                return
            if retired:
                if r[0x75f] == 3:
                    raise ValueError(("post-transfer warp", frame))
                return
            if r[0x772] != 3:
                if r[0x75f] == 3 or not (fell or r[14] == 2):
                    raise ValueError(("unexpected room transfer", frame, r[14]))
                retired = True
                print(movie.name, label, frame-CONTROL, "reset", *sample(r), 0)
                return
            fell |= 2 <= r[181] < 128
            check_lips(r)
            row = sample(r)
            if r[231]+256*r[232] != 0xac37 or r[233]+256*r[234] != 0xa0d8:
                raise ValueError(("stream pointer", frame))
            if prev is None:
                if row != (0, 0, 24, 0, 0, 0, 16):
                    raise ValueError(("initial state", row))
                event = "load"
            else:
                try:
                    if fell:
                        # Allow any lock while falling. Still check the parser.
                        event = check(prev, (*row[:4], *prev[4:6], row[6]))
                        if row[5] == prev[5]+1:
                            event = "bump"
                        elif row[5] != prev[5]:
                            raise ValueError("unexpected warp change during fall")
                        elif row[4] != prev[4]:
                            event = "fall-lock"
                    else:
                        event = check(prev, row)
                except ValueError as error:
                    raise ValueError((movie.name, label, frame, prev, row)) from error
            if event in ("toggle", "write", "bump"):
                events.append((event, frame-CONTROL, row[0]))
            if r[0x75f] == 3:
                if r[14] != 3 or row[5] != 4 or r[0x86] >= 96 or row[0] < 2816:
                    raise ValueError(("destination", row))
                x = 256*r[109]+r[134]
                base = 0x5d0 + (r[206]//16)*16
                if not (2852 <= x <= 2860 and r[base+2] == 16 and r[base+3] == 17):
                    raise ValueError(("bad pipe contact", frame, x, r[206]))
                entered = True
            counts[event] += 1
            print(movie.name, label, frame-CONTROL, event, *row, int(entered))
            prev = row

        for _ in replay(core, path, rom, pads[:CONTROL+1340], after_frame=capture):
            pass
        seq = [e for e, _, _ in events]
        if seq.count("bump") > 1 or (not fell and seq != ["toggle", "bump", "write"][:len(seq)]):
            raise ValueError((label, events))
        if label in ("original", "retimed") and not entered:
            raise ValueError(("missing control entry", label))
        print(movie.name, label, events, entered, fell, retired, file=sys.stderr)
    print(movie.name, counts, file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as name:
        directory = Path(name)
        prove(rom, directory)
        path = directory / "game.nes"
        path.write_bytes(rom)
        run(args.core, path, rom, args.happy, False)
        run(args.core, path, rom, args.maru, True)


if __name__ == "__main__":
    main()
