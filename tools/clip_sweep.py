"""Hold each controller mask at successive offsets after the raised-pipe collision."""

import argparse
from collections import Counter, deque
from contextlib import closing
import ctypes as c
from itertools import islice, product
from pathlib import Path
import sys
import tempfile

from check_castle import BOUNDARIES, climb, project
from hop_search import PADS, state_api
from replay import read_movie, read_rom, replay


def sweep(core_path, path, rom, movie, index, final, approach, steps, first, lower):
    start = BOUNDARIES[index][1]
    hit = (246, 249)[index]
    pads = read_movie(movie, rom)[2:]
    if lower:
        pads[start+hit-11] = (0, 0)
    fork = hit-70 if approach else hit
    pending = deque(pads[:start+fork])
    core = state_api(core_path)
    rows = []
    ram = None

    def schedule():
        while pending:
            yield pending.popleft()

    def capture(frame, view):
        nonlocal ram
        ram = view
        vy = ((view[0x9f]+128) % 256-128)*256 + view[0x433]
        rows.append((*project(view), view[206], view[0x490], vy, view[0x618],
                     view[0x45], view[0x703], view[0x783], view[13], view[0x70e], view[0x6fc],
                     view[0x416], view[0x637], view[0x638], view[0x647], view[0x648]))

    def motion(row):
        return (*row[:3], *row[11:14], row[3])

    counts = Counter()
    with closing(replay(core_path, path, rom, schedule(), after_frame=capture)) as frames:
        for _ in islice(frames, start+fork):
            pass
        size = core.retro_serialize_size()
        saved = c.create_string_buffer(size)
        root = rows[-1]
        if not size or not core.retro_serialize(saved, size):
            raise ValueError("save failed")
        if first:
            # Traverse the full depth-five tree, sharing only identical
            # input prefixes. Encode masks as indices into PADS.
            rows[:] = [root]
            snapshots = [c.create_string_buffer(size) for _ in range(5)]
            if root[8] & 1 or not 0 <= root[1] <= 255 or root[7] != (112 if lower else 96):
                raise ValueError(("contact", root))

            def extend(depth, code):
                snapshot = snapshots[depth]
                expected = bytes(ram)
                if not core.retro_serialize(snapshot, size):
                    raise ValueError("prefix save failed")
                for digit, mask in enumerate(PADS):
                    del rows[depth+1:]
                    if not core.retro_unserialize(snapshot, size) or bytes(ram) != expected:
                        raise ValueError("prefix restore failed")
                    pending.append((mask, 0))
                    next(frames)
                    if steps is not None:
                        a, b = rows[-2:]
                        steps[depth+1, a[0], a[1], a[8] & 3, a[3], a[14], b[16],
                              ram[0x701]*256+ram[0x702], ram[0x450], ram[0x456],
                              b[0], b[1], b[8] & 3, b[3], b[7],
                              a[7]*256+a[17], a[9], b[17], b[9], b[10], ram[0x628], b[19]] += 1
                    key = code*16+digit
                    if depth < 4:
                        extend(depth+1, key)
                        continue
                    launch = next((i for i in range(1, 6) if rows[i][3] == 1), 0)
                    x, v = rows[5][:2]
                    ok = (x < 2419*256 and v <= 1543) or (x < 2423*256 and v <= 255)
                    counts[launch, rows[2][1] > 255, ok] += 1
                    print(index, f"{key:05x}", launch, rows[1][1], rows[1][8],
                          rows[2][1], x-2419*256, v, rows[5][7], int(ok))
            extend(0, 0)
            if counts != Counter({(j, False, True): 16**5//2 for j in (0, 1)}):
                raise ValueError(("five moves", counts))
            print(movie.name, counts, file=sys.stderr)
            return
        if approach:
            base = pads[start+fork:start+hit+16] + [(129, 0)]*3 + [(161, 0)]
            for edit, mask in product(range(90), PADS):
                if not core.retro_unserialize(saved, size) or project(ram) != root[:7]:
                    raise ValueError("approach restore failed")
                suffix = base.copy()
                suffix[edit] = (mask | (32 if edit == 89 else 0), 0)
                pending.extend(suffix)
                rows.clear()
                for _ in suffix:
                    next(frames)
                x, _, _, state, engine, *_ = rows[-1]
                print(movie.name, edit-69, mask, rows[69][0]-2419*256, rows[69][1],
                      rows[74][0]-2419*256, rows[74][1], x-2436*256, rows[-1][7], state, engine,
                      rows[69][7], rows[69][3], rows[69][8], *rows[69][18:22])
                contact = rows[69]
                if 2418*256 <= contact[0] < 2423*256 and not contact[8] & 1:
                    if contact[18:22] != (0, 20, 0, 98):
                        raise ValueError(("pipe neighbours", contact))
                    if not contact[3] and (contact[0] < 2419*256 or
                                           contact[7] not in (96, 112) or
                                           not 0 <= contact[1] <= 255):
                        raise ValueError(("grounded contact", contact))
                counts[engine, state, x >= 2436*256] += 1
                if any(r[4] == 3 and r[0] >= 2436*256 for r in rows):
                    raise ValueError(("early entry", movie, edit, mask))
                if not index and suffix == base and x != 2436*256-16:
                    raise ValueError("near miss changed")
            print(movie.name, counts, file=sys.stderr)
            return
        if final:
            # Keep both published prefixes through tick 16. Enumerate
            # all four subsequent movement masks with Down on tick 20.
            pending.extend(pads[start+hit:start+hit+16])
            for _ in range(16):
                next(frames)
            prefix = rows[-17:]
            if not core.retro_serialize(saved, size):
                raise ValueError("late save failed")
            if prefix[16][1] >= 6400 or prefix[16][3] or prefix[16][7] != 64:
                raise ValueError("unexpected tick-16 launch state")
            for keys in product(PADS, repeat=4):
                if not core.retro_unserialize(saved, size) or project(ram) != prefix[-1][:7]:
                    raise ValueError("late restore failed")
                rows[:] = prefix
                pending.extend((key, 0) for key in keys[:3])
                pending.append((keys[3] | 32, 0))
                for _ in range(4):
                    next(frames)
                x, v, _, state, engine, *_ = rows[-1]
                # These prefixes start on the lip. Any later jump must
                # still be rising on the final tick, even on early release.
                launch = next((j for j in range(17, 21) if rows[j][3]), 0)
                if launch and (state != 1 or rows[20][9] >= 0 or rows[20][7] >= 64):
                    raise ValueError(("short jump", keys, rows[16:]))
                for j in range(17, launch or 21):
                    if rows[j][7] != 64 or rows[j][10] != 16:
                        raise ValueError(("unsupported", keys, j, rows[j]))
                if not climb(rows, 0, 19 if launch else 20):
                    raise ValueError(("climb", keys, rows[16:]))
                if steps is not None:
                    for j in range(6, 21):
                        a, b = rows[j-1], rows[j]
                        steps[(*motion(a), a[14], a[15], a[8] & 3, b[16], *motion(b))] += 1
                print(movie.name, *keys, x-2436*256, v, state, engine,
                      launch, rows[19][1], rows[20][9], rows[20][7])
                counts[engine, state, x >= 2436*256] += 1
                if engine == 3:
                    raise ValueError(("early entry", movie, keys, rows[-4:]))
                if keys == (129, 129, 129, 129) and index == 0 and x != 2436*256-16:
                    raise ValueError("near miss changed")
            print(movie.name, counts, file=sys.stderr)
            return
        for i in range(21):
            for mask in (PADS if i < 20 else (0,)):
                if not core.retro_unserialize(saved, size) or project(ram) != root[:7]:
                    raise ValueError("restore failed")
                suffix = pads[start+hit:start+hit+i] + [(mask, 0)]*(20-i)
                suffix[-1] = (suffix[-1][0] | 32, 0) if i < 20 else suffix[-1]
                pending.extend(suffix + [(32, 0)]*3)
                rows[:] = [root]
                for _ in range(23):
                    next(frames)
                entry = next((j for j, r in enumerate(rows) if r[4] == 3), None)
                if i == 20 and entry != 21:
                    raise ValueError("reference failed")
                excess = max(rows[j+1][0]-rows[j][0]-16*min(24, (711+416*(j-2))//256)
                             for j in range(4, 20))
                x4 = rows[4][0]-2419*256
                x20 = rows[20][0]-2436*256
                if entry is not None and (entry < 21 or not climb(rows, 0, entry)):
                    raise ValueError(("uncovered", movie.name, i, mask, entry, rows))
                if index == 0 and i == 16 and mask == 129:
                    if (excess, x20, entry) != (48, -16, 21):
                        raise ValueError("missing walking-cap counterexample")
                counts[x4 >= 0, excess > 0, x20 >= 0, entry] += 1
                print(movie.name, i, mask, x4, excess, x20, entry, rows[4][1], rows[4][7])
    print(movie.name, counts, file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "maru"):
        parser.add_argument(name, type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--approach", action="store_true", help="mutate one of 90 inputs")
    group.add_argument("--first", action="store_true", help="exhaust five moves after contact")
    group.add_argument("--final", action="store_true", help="exhaust the last four masks")
    parser.add_argument("--lower", action="store_true", help="release ten ticks before contact for Y=112")
    parser.add_argument("--steps", type=Path, help="write deduplicated --first or --final motion observations")
    args = parser.parse_args()
    if args.lower and not args.first:
        parser.error("--lower needs --first")
    if args.steps and not (args.first or args.final):
        parser.error("--steps needs --first or --final")
    steps = Counter() if args.steps else None
    rom = read_rom(args.rom)
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for index, movie in enumerate((args.happy, args.maru)):
            sweep(args.core, path, rom, movie, index, args.final, args.approach, steps, args.first, args.lower)
    if steps is not None:
        with args.steps.open("w") as f:
            for row, count in sorted(steps.items()):
                print(count, *row, file=f)


if __name__ == "__main__":
    main()
