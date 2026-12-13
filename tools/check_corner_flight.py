# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the five-move Y=176 branch of CornerFlight on the World PRG.

Use the actual player gravity and background subroutines. Prescribe
horizontal speed bytes to stress the upper bound. Each line reports one
call, including the one ending a rise or crossing back below X=469.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_wall_descent import observe, snapshot
from prove_accel import PRG_DIGEST
from replay import read_rom


def gravity(cpu, ram, force):
    cpu.memory[:2048] = ram
    cpu.memory[0x709] = force
    cpu.pc, cpu.sp, cpu.x, cpu.p = 0xbf59, 0xfd, 0, cpu.UNUSED
    cpu.stPushWord(0x7fff)
    for _ in range(100):
        if cpu.pc == 0x8000 and cpu.sp == 0xfd:
            return bytearray(cpu.memory[:2048])
        cpu.step()
    raise ValueError("gravity timeout")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "maru"):
        parser.add_argument(name, type=Path)
    args = parser.parse_args()
    rom = read_rom(args.rom)
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC PRG")
    ram = snapshot(args.core, rom, args.maru)
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    counts = Counter()
    print("coin start direction launch force initial reset k speed raw y vy origin exit_x "
          "exit_y exit_speed mode exit_vy stop pickup loss test")
    for case in product((0, 1), range(469*256, 475*256, 16), (1, 2), (-5, -4),
                        (0, 144, 255), (-1, 0, 12, 14), (-1, 2)):
        coin, start, direction, launch, force, initial, reset = case
        m = bytearray(ram)
        if not coin:
            m[0x67d] = 0
        m[0xce], m[0x416], m[0x9f], m[0x433] = 176, 0, launch % 256, 0
        pos, speed, pickups = start, initial, 0
        packed_y, packed_v = 176*256, launch*256
        for k in range(1, 6):
            m = gravity(cpu, m, force)
            packed_y += packed_v
            packed_v += force
            observed = (256*m[0xce] + m[0x416], 256*((m[0x9f]+128) % 256 - 128) + m[0x433])
            if observed != (packed_y, packed_v):
                raise ValueError(("packed gravity mismatch", case, k, observed, packed_y, packed_v))
            raw = pos + 16*speed
            m[0x400] = raw % 256
            y, vy = m[0xce], (m[0x9f]+128) % 256 - 128
            if not (176-5*k <= y < 176 and -5 <= vy <= 0 and (vy < 0 or k == 5)):
                raise ValueError(("gravity mismatch", case, k, y, vy))
            result = observe(cpu, m, True, raw//256, y, speed % 256, vy, direction=direction, mode=1)
            origin, x, height, velocity, mode = result
            out = bytearray(cpu.memory[:2048])
            stop = x*256 + out[0x400]
            pickup = int(bool(m[0x67d]) and not out[0x67d])
            pickups += pickup
            loss = 256*k - (stop-start)
            if out[0x9f] < 128:
                resumed = (mode == 0 and height in (144, 160, 176) or
                           mode != 0 and 133 <= height <= 175)
                test = "resume" if resumed else "unexpected"
            elif k == 1 and raw >= 472*256:
                test = "unexpected"
            elif (height != y or mode == 0 or pickups > 1 or
                  any(out[i] != m[i] for i in (0x416, 0x9f, 0x433))):
                test = "unexpected"
            elif pickup:
                test = "coin" if y >= 160 and stop == raw and velocity == speed % 256 else "unexpected"
            elif origin == "side" and stop <= min(raw, pos-16) and velocity in (0, 255):
                test = "wall"
            else:
                test = "unexpected"
            if test in ("coin", "wall"):
                if loss < 272*k-240*pickups:
                    test = "unexpected"
                elif stop < 469*256:
                    test = "recross"
            counts[k, test] += 1
            print(*case, k, speed, raw, y, vy, *result, out[0x9f], stop, pickup, loss, test)
            if test not in ("coin", "wall"):
                break
            # At most 15 after a fast pickup, otherwise at most 2 after a reset.
            speed = min(15, max(0, speed)+2) if pickup else reset
            m, pos = out, stop
    print(dict(counts), file=sys.stderr)
    if any(test == "unexpected" for _, test in counts) or not all(
            counts[key] for key in ((1, "coin"), (1, "resume"), (1, "wall"), (5, "wall"))):
        raise ValueError("check corner flight observations")


if __name__ == "__main__":
    main()
