"""Test large horizontal resets near ordinary 4-2 landings.

Use the two patched QuickNES cores from check_ground_trace.py. Each
transition appears once, marked by its distance to the latest $DD47
(including the root state). Test both six-update windows, ages 0..5
and 1..6. For the latter, age comes from the latest strictly earlier
landing. Retain out-of-range transitions as controls. Heights,
positions and speeds are packed in 256ths, except for the signed
horizontal speed byte in sixteenths of a pixel per update.
"""

import argparse
from collections import Counter
import ctypes as c
import hashlib
from pathlib import Path
import sys
import tempfile

from check_ground_trace import AIR, COMMON, FEET, GROUND, LANDING, LENGTH, trace
from hop_search import state_api
from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom


SNAP = 0xdd47
BEFORE_HEAD = 0xdc8c
BUMP = 0xbced
STOP = 0xdcf4
WALL = 0xdf4b
FOOT_PUSH = 0xdd41
RETURN = 0xb15d
SHARED = (BEFORE_HEAD, STOP, FEET, FOOT_PUSH, WALL, RETURN)
SEEDS = (420240, 420272)


def signed(value, bits):
    half = 1 << (bits - 1)
    return (value + half) % (2 * half) - half


def state(ram):
    return (65536*ram[0x6d] + 256*ram[0x86] + ram[0x400], signed(ram[0x57], 8),
            256*ram[0xce] + ram[0x416], signed(256*ram[0x9f] + ram[0x433], 16), ram[0x1d])


def large(gain, speed):
    return gain > 64 and speed <= 0


def collect(core_path, path, rom, pads, mask, seed, keep):
    # A second handle reads the live instrumented log while trace is suspended.
    core = state_api(core_path)
    if mask:
        size = c.c_uint.in_dll(core, "quicknes_mask_count")
        log = ((c.c_uint*8)*16384).in_dll(core, "quicknes_mask_log")
    else:
        size = c.c_uint.in_dll(core, "retro_gap_count")
        log = ((c.c_uint*15)*8192).in_dll(core, "retro_gap_samples")
    for trial, tick, buttons, (ram, events, _, _) in trace(core_path, path, rom, pads, mask, seed, keep=keep):
        if not tick:
            # The saved root RAM and events are valid, the live log is not.
            yield (trial, tick, buttons, ram), events, ()
        elif mask:
            pcs = memoryview(log).cast("B").cast("I")[:size.value*8:8]
            yield (trial, tick, buttons, ram), events, tuple(p for p in pcs if p in SHARED or p == BUMP)
        else:
            yield (trial, tick, buttons, ram), events, tuple(
                tuple(row) for i in range(size.value) if (row := log[i])[0] in SHARED)


def rows(args, path, rom, pads, seed):
    masks = list(collect(args.mask, path, rom, pads, True, seed, args.keep))
    gaps = collect(args.gap, path, rom, pads, False, seed, args.keep)
    for (key, pcs, markers), (ref, events, samples) in zip(masks, gaps, strict=True):
        trial, tick, (pad, _), ram = key
        if key != ref or tuple(pc for pc in markers if pc != BUMP) != tuple(s[0] for s in samples):
            raise ValueError(("paired replay", trial, tick))
        if tuple(p for p in pcs if p in COMMON) != tuple(e[0] for e in events):
            raise ValueError(("shared events", trial, tick))
        landing = SNAP in pcs
        if landing and tuple(pc for pc in pcs if pc in LANDING) != LANDING:
            raise ValueError(("landing path", trial, tick, pcs))
        if not tick:
            before = state(ram)
            latest = 0 if landing else None
            head_since = False
            continue
        after = state(ram)
        dispatch = [pc for pc in pcs if pc in (GROUND, AIR)]
        if len(dispatch) != 1 or markers.count(RETURN) != 1 or samples[-1][5] != after[0]//256:
            raise ValueError(("dispatch or return", trial, tick, pcs, markers))
        if any(markers.count(p) > 1 for p in SHARED):
            raise ValueError(("ambiguous collision", trial, tick, markers))
        by_pc = {s[0]: s for s in samples}
        head = "block" if BUMP in markers else "stop" if STOP in markers else "-"
        prior_age = -1 if latest is None else tick-latest
        prior_head = latest is not None and (head_since or head != "-")
        if landing:
            latest = tick
        head_since = not landing and prior_head
        age = -1 if latest is None else tick-latest
        foot = by_pc.get(FEET)
        if foot:
            y, vy, offset = foot[6], signed(foot[7], 16), foot[6] % 4096
            spring = foot[13]
        else:
            y = vy = offset = spring = "-"
        pre = signed(by_pc[BEFORE_HEAD][7], 16) if BEFORE_HEAD in by_pc else "-"
        push = "foot" if FOOT_PUSH in markers else "side" if WALL in markers else "-"
        correction = after[0]//256 - by_pc[WALL][5] if WALL in markers else 0
        gain = after[0]-before[0]
        yield (trial, tick, pad, *before, *after, gain, int(463 <= after[0]//256 <= 478),
               int(large(gain, after[1])), int(landing), age, prior_age, int(prior_head),
               "ground" if GROUND in pcs else "air",
               pre, head, int(head_since), y, vy, offset, spring, push, correction)
        before = after


def run(args, path, rom):
    pads = read_movie(args.movie, rom)[2:]
    header = ("seed_base trial tick pad x0 vx0 y0 vy0 mode0 x1 vx1 y1 vy1 mode1 gain in_range "
              "large landing age prior_age prior_head caller pre_head_vy head head_since foot_y foot_vy offset "
              "spring push correction")
    print(header.replace(" ", "\t"))
    controls = {}
    stats = Counter()
    for seed in SEEDS:
        count = 0
        for row in rows(args, path, rom, pads, seed):
            count += 1
            trial, tick = row[:2]
            if trial < 17:
                if seed == SEEDS[1]:
                    if controls[trial, tick] != row:
                        raise ValueError(("control changed", trial, tick))
                    continue
                controls[trial, tick] = row
            print(seed, *row, sep="\t")
            sample = dict(zip(header.split(), (seed, *row), strict=True))
            stats["updates"] += 1
            if not sample["in_range"]:
                continue
            age = sample["age"]
            stats["in_range"] += 1
            stats["in_range_large"] += sample["large"]
            if 0 <= age <= 5:
                if sample["foot_vy"] == "-":
                    stats["no_foot"] += 1
                elif sample["foot_vy"] < 0:
                    stats["rising"] += 1
                elif sample["offset"] < 1280:
                    stats["low_offset"] += 1
                else:
                    stats["down_high_offset"] += 1
            for group, active, head in (
                ("including", 0 <= age <= 5, sample["head_since"]),
                ("following", 1 <= sample["prior_age"] <= 6, sample["prior_head"]),
            ):
                if active:
                    stats[group] += 1
                    stats[group+"_large"] += sample["large"]
                    stats[group+"_head"] += head
                    stats[group+"_no_head_large"] += sample["large"] and not head
                    stats[group+"_variations"] += trial != 0
                    stats[group+"_variation_large"] += sample["large"] and trial != 0
        if count != 49*LENGTH:
            raise ValueError(("incomplete batch", seed, count))
    if stats["updates"] != 81*LENGTH or not stats["including"] or not stats["following"]:
        raise ValueError(("incomplete coverage", stats))
    print(args.movie.name, dict(stats), file=sys.stderr)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("mask", "gap", "rom", "movie"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--keep", type=int, choices=range(LENGTH), default=0,
                        help="retain the first N movie updates before varying inputs")
    args = parser.parse_args()
    if large(64, 0) or large(65, 1) or not large(65, 0) or not large(65, signed(255, 8)):
        raise ValueError("insensitive reset control")
    rom = read_rom(args.rom)
    if hashlib.sha256(rom[16:32784]).hexdigest() != PRG_DIGEST:
        parser.error("expected NTSC cartridge")
    with tempfile.TemporaryDirectory() as folder:
        path = Path(folder)/"game.nes"
        path.write_bytes(rom)
        run(args, path, rom)


if __name__ == "__main__":
    main()
