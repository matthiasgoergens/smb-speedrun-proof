# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Sweep all ordinary launch speed bytes on a QuickNES 4-2 wall map.

Carry gravity and background results between calls. Horizontal speeds
are prescribed independently of controller reachability. Start the loss
window after the first wall reset, allowing a coin pickup to delay it.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_corner_flight import gravity
from check_wall_descent import observe, snapshot
from prove_accel import PRG_DIGEST
from replay import read_rom


# Slow, medium and fast with one held move, then a sustained fast jump.
PROFILES = ((-4, 32, 112), (-4, 30, 96), (-5, 40, 144), (-5, 40, 40))
STARTS = (469*256, 469*256+128, 470*256, 472*256-16, 472*256, 473*256,
          474*256+64, 476*256-16)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "maru"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--allow-bursts", action="store_true",
                        help="continue past a move gaining more than one pixel")
    args = parser.parse_args()
    rom = read_rom(args.rom)
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC PRG")
    ram = snapshot(args.core, rom, args.maru)
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    counts = Counter()
    print("base coin start direction launch first later initial reset k speed raw y vy origin "
          "exit_x exit_y exit_speed mode exit_vy stop pickup wall loss test")
    for base, coin, start, direction, profile, initial, reset in product(
            (144, 160, 176), (0, 1), STARTS, (1, 2), PROFILES, range(-40, 41), (-1, 2)):
        launch, first, later = profile
        m = bytearray(ram)
        if not coin:
            m[0x67d] = 0
        m[0xce], m[0x416], m[0x9f], m[0x433] = base, 0, launch % 256, 0
        pos, speed, pickups = start, initial, 0
        wall, anchor = 0, 0
        packed_y, packed_v = base*256, launch*256
        for k in range(1, 7):
            force = first if k == 1 else later
            m = gravity(cpu, m, force)
            packed_y += packed_v
            packed_v += force
            y, vy = m[0xce], (m[0x9f]+128) % 256 - 128
            if (256*y + m[0x416], 256*vy + m[0x433]) != (packed_y, packed_v):
                raise ValueError(("gravity mismatch", base, profile, k, y, vy))
            raw = pos + 16*speed
            m[0x400] = raw % 256
            result = observe(cpu, m, True, raw//256, y, speed % 256, vy,
                             direction=direction, mode=1)
            origin, x, height, velocity, mode = result
            out = bytearray(cpu.memory[:2048])
            stop = x*256 + out[0x400]
            pickup = int(bool(m[0x67d]) and not out[0x67d])
            pickups += pickup
            if stop < 469*256:
                test = "recross"
            elif stop > pos+256 and not args.allow_bursts:
                test = "cap"
            elif out[0x9f] < 128:
                resumed = (mode == 0 and height in (128, 144, 160, 176) or
                           mode != 0 and 133 <= height <= 175)
                test = "resume" if resumed else "unexpected"
            elif (k == 1 and max(raw, stop) >= 472*256 or height != y or mode == 0 or
                  any(out[i] != m[i] for i in (0x416, 0x9f, 0x433))):
                test = "unexpected"
            elif pickup:
                valid = (pickups == 1 and base == 176 and y >= 160 and
                         stop == raw and velocity == speed % 256)
                test = "coin" if valid else "unexpected"
            elif (origin == "side" and stop == raw - (256 if speed >= 0 else 0)
                  and velocity == min(speed, 0) % 256):
                if not wall:
                    wall, anchor = k, stop
                test = "wall" if stop-pos <= 384 else "unexpected"
            elif base == 144 and k == 5 and stop <= raw:
                test = "clear"
            else:
                test = "unexpected"
            loss = 256*(k-wall) - (stop-anchor) if wall else 0
            if test in ("coin", "wall", "clear") and wall and k == wall+4:
                test = "complete" if loss >= 1040 else "unexpected"
            counts[k, test] += 1
            print(base, coin, start, direction, *profile, initial, reset, k, speed, raw,
                  y, vy, *result, out[0x9f], stop, pickup, wall, loss, test)
            if test not in ("coin", "wall"):
                break
            speed = min(40, speed+2) if pickup else reset
            m, pos = out, stop
        else:
            raise ValueError("no reset within two rising moves")
    print(dict(counts), file=sys.stderr)
    controls = [(1, "coin"), (1, "recross"), (1, "resume"), (5, "complete"), (6, "complete")]
    if not args.allow_bursts:
        controls.append((1, "cap"))
    if any(test == "unexpected" for _, test in counts) or not all(counts[key] for key in controls):
        raise ValueError("check corner reset observations")


if __name__ == "__main__":
    main()
