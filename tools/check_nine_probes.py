# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare packed vertical flight to the NTSC gravity routine, without a movie."""

import argparse
from collections import Counter, deque
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_raised_turns import run_to
from prove_accel import PRG_DIGEST
from replay import read_rom


CLASSES = {"slow": (-1024, 32, 112), "medium": (-1024, 30, 96), "fast": (-1280, 40, 144)}


def advance(cpu, y, v, gravity, fixture):
    m = cpu.memory
    m[0x709] = gravity
    cpu.pc, cpu.sp, cpu.p = 0xbf4d, 0xfd, cpu.UNUSED
    cpu.stPushWord(0x7fff)
    run_to(cpu, 0x8000)
    y += v
    v += gravity
    if v >= 1024 and v % 256 >= 128:
        v = 1024
    actual_y = 65536*(m[0xb5]-1) + 256*m[0xce] + m[0x416]
    actual_v = 256*((m[0x9f]+128) % 256-128) + m[0x433]
    if (actual_y, actual_v, cpu.sp) != (y, v, 0xfd):
        raise ValueError(("gravity", fixture, actual_y, actual_v, y, v, cpu.sp))
    return actual_y, actual_v


def record(window, counts, y, v, fixture):
    if not (0 <= v and 1280 <= y % 4096 and 0 <= y < 207*256):
        window.clear()
        return
    if len(window) == 7:
        counts[fixture[0], 8] += 1
        if fixture[0] == "fast":
            raise ValueError(("eight fast probes", fixture, list(window), y))
    window.append(y // 4096)
    if len(window) == 7:
        counts[fixture[0], 7] += 1
        if window[0] != window[-1]:
            raise ValueError(("seven probes crossed rows", fixture, list(window)))


def crossing_control(cpu):
    # Prescribed descending state. The third update skips the landing
    # offsets. The seventh probe must break the streak.
    m = cpu.memory
    m[:2048] = bytes(2048)
    y, v = 7*4096 + 1946, 1000
    m[0xb5], m[0xce], m[0x416] = 1, y//256, y%256
    m[0x9f], m[0x433] = v//256, v%256
    window, counts = deque(maxlen=7), Counter()
    for tick in range(7):
        fixture = "control", 0, 0, tick
        if tick:
            y, v = advance(cpu, y, v, 144, fixture)
        record(window, counts, y, v, fixture)
        print(*fixture, 144, y, v, len(window), file=sys.stderr)
        if tick == 5 and list(window) != [7, 7, 7, 8, 8, 8]:
            raise ValueError(("missing six-probe crossing", list(window)))
    if window:
        raise ValueError("expected a landing offset on probe seven")


def check(cpu, kind, origin, hold, counts):
    m = cpu.memory
    m[:2048] = bytes(2048)
    v, rising, falling = CLASSES[kind]
    y = 256*origin
    m[0xb5], m[0xce], m[0x9f] = 1, origin, (v//256) % 256
    streak = 0
    window = deque(maxlen=7)
    for tick in range(1, 65):
        gravity = rising if tick <= hold and v < 0 else falling
        fixture = kind, origin, hold, tick
        y, v = advance(cpu, y, v, gravity, fixture)
        record(window, counts, y, v, fixture)
        inside = v >= 0 and y >= 117*256 and y % 4096 >= 1280
        streak = streak+1 if inside else 0
        print(*fixture, gravity, y, v, streak)
        if streak >= 9:
            yield kind, origin, hold, tick-8


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    print("class origin hold tick gravity y v streak")
    crossing_control(cpu)
    counts = Counter()
    found = []
    for case in product(CLASSES, range(116, 188), range(1, 33)):
        found.extend(check(cpu, *case, counts))
    print("Probe windows", dict(counts), file=sys.stderr)
    if not all(counts[kind, 7] for kind in CLASSES):
        raise ValueError("missing seven-probe class")
    if not all(counts[kind, 8] for kind in ("slow", "medium")):
        raise ValueError("missing eight-probe control")
    if found != [("medium", 186, 28, 30), ("medium", 187, 31, 32)]:
        raise ValueError(("nine probes", found))
    print(found, file=sys.stderr)


if __name__ == "__main__":
    main()
