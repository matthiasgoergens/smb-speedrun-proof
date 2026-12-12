"""Check the NTSC random register and interval timer on power-on replays.

Each report row covers (previous event, event]. The seven-byte register
is sampled after each emulator frame. Reset observations are classified
using the mode task and game frame, independently of both clock values.
"""

import argparse
from collections import Counter
from pathlib import Path
import tempfile

from replay import read_movie, read_rom, replay


def shift(word):
    # Bit 1 of the first two bytes feeds the high end of the register.
    return (word >> 1) | (((word >> 49 ^ word >> 41) & 1) << 55)


def step(old, now):
    before = int.from_bytes(old[0x7a7:0x7ae], "big")
    after = int.from_bytes(now[0x7a7:0x7ae], "big")
    boot = now[0x770] == 0 and now[0x772] in (0, 1)
    load = now[0x770] == 1 and now[0x772] == 1
    if old[0x772] == 0 and now[9] == 0 and (boot or load):
        kind = "hold"
    elif now[0x776] & 1:
        kind = "pause"
    elif old[0x747] > 1:
        kind = "disabled"
    else:
        kind = "tick"
    expected = before if kind == "hold" else shift(before)
    phase = (old[0x77f] - int(kind == "tick")) % 21
    if (after, now[0x77f]) != (expected, phase):
        raise ValueError((kind, hex(before), hex(after), hex(expected), old[0x77f],
                          now[0x77f], phase, old[0x747], now[0x776]))
    return kind


def check(label, trace):
    if int.from_bytes(trace[3][0x7a7:0x7ae], "big") != 0xa5 << 48 or trace[3][0x77f]:
        raise ValueError(("unexpected seed or timer", label))
    totals = Counter()
    span = Counter()
    last = 3
    first = castle = final = spawn = draw = None
    holds = []
    cuts = iter(((0, 0, "control"), (0, 1, "1-2"), (3, 0, "4-1"),
                 (3, 1, "4-2"), (7, 0, "8-1"), (7, 1, "8-2"),
                 (7, 2, "8-3"), (7, 3, "castle")))
    cut = next(cuts)
    for frame in range(3, len(trace)):
        now = trace[frame]
        if frame > 3:
            try:
                kind = step(trace[frame-1], now)
            except ValueError as error:
                raise ValueError((label, frame, error.args)) from error
            span[kind] += 1
            totals[kind] += 1
            if kind == "hold":
                holds.append(frame)

        event = None
        control = (now[0x770], now[0x772], now[14]) == (1, 3, 8)
        dry = control and (now[0x75f], now[0x75c]) == (7, 3)
        x = 256*now[109] + now[134]
        if frame == 3:
            event = "seed"
        elif cut and (now[0x75f], now[0x75c]) == cut[:2] and (
                (now[0x770], now[0x772], now[14]) == (1, 0, 5) if cut[2] in ("1-2", "4-2")
                else control):
            event = cut[2]
            cut = next(cuts, None)
            if event == "control":
                first = frame
            elif event == "castle":
                castle = frame
        elif not final and dry and x == 4152:
            final, event = frame, "final"
        elif final and not spawn and now[16] and now[23] == 45:
            spawn, spawn_tick = frame, totals["tick"]
        elif spawn and not draw and now[0x6dc]:
            draw, event = frame, "draw"
            if totals["tick"] != spawn_tick+4 or now[0x6dc] != (33, 65, 17, 49)[now[0x7a8] % 4]:
                raise ValueError(("draw", label, spawn, frame, now[0x7a8], now[0x6dc]))
        if frame == len(trace)-1 and not event:
            event = "end"
        if event:
            print(label, event, frame, frame-last, span["tick"], span["hold"],
                  span["pause"], span["disabled"], frame-3-totals["hold"],
                  now[0x77f], now[9], now[0x7a8], now[0x6dc])
            last = frame
            span.clear()
    print("holds", label, *holds)
    return first, castle, final, spawn, draw, totals, holds


def pause(pads, after, duration=64):
    # Resume with the original movement buttons on the unpause frame.
    left, right = pads[after]
    return (pads[:after] + [(8, 0)] + [(0, 0)]*(duration-1)
            + [(left | 8, right)] + pads[after+1:])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "happy", "n1", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    happy, n1, maru = [read_movie(p, rom)[2:] for p in (args.happy, args.n1, args.maru)]
    streams = {
        "happy": happy[:17759],
        "n1": n1[:17760],
        "maru": maru[:17774],
        "run": happy[:17743] + [(129, 0)]*300,
        "pause-start": pause(happy, 194)[:17835],
        "pause-castle": pause(happy, 15221)[:17835],
        "pause-disabled": pause(happy, 17587, 62)[:17821],
        "pause-range": pause(happy, 17754, 62)[:17821],
        "pause-mid": pause(happy, 17756)[:17823],
        "pause-final": pause(happy, 17587)[:17823],
    }
    print("stream event frame elapsed ticks holds paused_shifts disabled_shifts",
          "total_shifts phase counter random_byte range")
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for label, pads in streams.items():
            trace = [None]
            for _ in replay(args.core, path, rom, pads,
                            after_frame=lambda _, r: trace.append(bytes(r))):
                pass
            if len(trace) != len(pads)+1:
                raise ValueError(("truncated", label))
            first, castle, final, spawn, draw, totals, holds = check(label, trace)
            expected_pause = 62 if label in ("pause-range", "pause-disabled") else 64 if label.startswith("pause-") else 0
            if totals["pause"] != expected_pause:
                raise ValueError(("pause coverage", label, totals))
            if label in ("happy", "n1", "maru", "pause-mid", "pause-final", "pause-range"):
                if (first, castle) != (194, 15221) or not final or not spawn or draw != len(pads):
                    raise ValueError(("missing milestone", label, first, castle, final, spawn, draw))
                if trace[castle][0x77f] != 1 or sum(f <= castle for f in holds) != 15:
                    raise ValueError(("castle phase or holds", label))
                if label == "pause-mid" and draw-spawn != 68:
                    raise ValueError("missing pause between spawn and draw")
                if totals["hold"] != 19 or totals["disabled"]:
                    raise ValueError(("unexpected clocks", label, totals))
            if label == "pause-range" and trace[draw][0x6dc] != 65:
                raise ValueError("missing long range draw")
            if label == "pause-disabled" and draw:
                raise ValueError("unexpected draw after early pause")
            if label in ("run", "pause-disabled") and not totals["disabled"]:
                raise ValueError("missing timer disable control")


if __name__ == "__main__":
    main()
