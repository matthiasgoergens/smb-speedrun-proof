# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the NTSC wall-collision routine against its byte arithmetic."""

import argparse
from dataclasses import dataclass
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from replay import read_rom


PRG_DIGEST = "5374abb64cfb9b5d961856c60166cedc55859164cf2b8867730e144fa2bdd594"
ENTRY = 0xDF4B
SPEED, FORCE, ABSOLUTE = 0x57, 0x0705, 0x0700
PAGE, PIXEL, FRACTION = 0x6D, 0x86, 0x0400
COLLISION, TIMER = 0x0490, 0x0785


class Memory(list):
    def __init__(self, prg):
        super().__init__([0] * 0x8000 + list(prg))
        self.writes = []

    def __setitem__(self, key, value):
        super().__setitem__(key, value)
        self.writes.append((key, value))


@dataclass(frozen=True)
class Case:
    selector: int
    speed: int
    page: int
    pixel: int
    fraction: int = 0xA5
    force: int = 0x5A
    absolute: int = 0xCB
    collision: int = 0xFF
    timer: int = 0xEC
    carry: int = 0


def seed(case):
    return {
        0: case.selector, SPEED: case.speed, PAGE: case.page, PIXEL: case.pixel,
        FRACTION: case.fraction, FORCE: case.force, ABSOLUTE: case.absolute,
        COLLISION: case.collision, TIMER: case.timer,
    }


def observe(cpu, case):
    ram = cpu.memory
    initial = seed(case)
    for address, value in initial.items():
        ram[address] = value
    cpu.pc = ENTRY
    cpu.sp = 0xFD
    cpu.p = cpu.UNUSED | case.carry
    cpu.stPushWord(0x7FFF)
    ram.writes.clear()
    for _ in range(48):
        cpu.step()
        if cpu.pc == 0x8000 and cpu.sp == 0xFD:
            return (
                tuple(ram[address] for address in initial),
                tuple(ram.writes), cpu.a, cpu.x, cpu.y, bool(cpu.p & cpu.CARRY),
            )
    raise ValueError("ImpedePlayerMove failed to return")


def expected(case):
    left = case.selector == 1
    side = 1 if left else 2
    compare = (case.speed - (0 if left else 1)) % 256
    # BMI/BPL read N from CPY's wrapped byte subtraction. In the right
    # branch, $80 yields $7F and therefore skips the push.
    negative = compare >= 128
    push = not negative if left else negative
    collision = case.collision & ~side
    ram = seed(case)
    writes = []
    if push:
        delta = -1 if left else 1
        position = case.page * 256 + case.pixel + delta
        page, pixel = divmod(position % 65536, 256)
        sign = 255 if left else 0
        writes.extend(((TIMER, 16), (SPEED, 0), (0, sign), (PIXEL, pixel), (PAGE, page)))
        y = sign
        carry = position >= 0 if left else position >= 65536
    else:
        y = case.speed
        carry = case.speed >= (0 if left else 1)
    writes.append((COLLISION, collision))
    ram.update(writes)
    return tuple(ram.values()), tuple(writes), collision, side, y, carry


def cases():
    boundaries = (0, 1, 127, 128, 254, 255)
    for speed, side, page, pixel in product(range(256), (1, 2), boundaries, boundaries):
        yield Case(
            side, speed, page, pixel,
            fraction=(speed + pixel) % 256, force=(speed + page) % 256,
            absolute=(speed + page + pixel) % 256,
            collision=(speed + page + pixel + side) % 256,
            timer=(speed + pixel + side) % 256, carry=(speed + page) & 1,
        )
    for selector, speed, (page, pixel) in product(
        range(256), range(256), ((0, 0), (255, 255))
    ):
        yield Case(selector, speed, page, pixel, carry=speed & 1)
    for side, speed, collision in product((1, 2), (0, 1, 127, 128, 129, 255), range(256)):
        yield Case(side, speed, 1, 0, collision=collision)


def controls(cpu):
    trials = (
        # CPY #0 would push at -128 where CPY #1 does not.
        (0xDF61, 1, 0, Case(2, 128, 255, 255)),
        # A set carry adds an extra pixel through the low-byte ADC.
        (0xDF76, 0x18, 0x38, Case(2, 0, 255, 255)),
        # INY in place of DEY changes the page sign extension.
        (0xDF73, 0x88, 0xC8, Case(1, 0, 0, 0)),
        (0xDF84, 0x2D, 0x0D, Case(1, 255, 0, 0)),
        (0xDF67, 16, 17, Case(2, 0, 0, 0)),
    )
    for address, original, mutation, case in trials:
        ram = cpu.memory
        if ram[address] != original or observe(cpu, case) != expected(case):
            raise ValueError(f"unmodified control differs at 0x{address:04x}")
        ram[address] = mutation
        try:
            result = observe(cpu, case)
        finally:
            ram[address] = original
        if result == expected(case):
            raise ValueError(f"mutation at 0x{address:04x} went undetected")
    return len(trials)


def probe_run(cpu, pc, pixel, speed, block, floor, y, vy, force, correction):
    """Stop at the side probes or after the wall handler returns."""
    ram = cpu.memory
    ram[PAGE], ram[PIXEL] = divmod(pixel, 256)
    ram[0xEB], ram[0xCE], ram[0x9F], ram[0x45] = 14, y, vy % 256, 1
    ram[0x67D] = 0
    ram[0x66E], ram[0x67E], ram[0x67F], ram[0x70E] = block, floor, floor, 0
    ram[SPEED], ram[FORCE], ram[COLLISION] = speed % 256, force, 255
    cpu.pc, cpu.x, cpu.y, cpu.sp, cpu.p = pc, 0, 14, 0xFD, cpu.UNUSED
    cpu.stPushWord(0x7FFF)
    ram.writes.clear()
    side = None
    for _ in range(400):
        if cpu.pc == ENTRY:
            side = ram[0]
        if cpu.pc in (0xDD5E, 0x8000):
            break
        cpu.step()
    actual = cpu.pc, side, ram[SPEED], ram[FORCE], cpu.sp
    if correction:
        goal = 0x8000, 1, min(speed, 0) % 256, force, 0xFD
    else:
        goal = 0xDD5E, None, speed % 256, force, 0xFB
    if actual != goal:
        raise ValueError((pc, pixel, speed, block, floor, y, vy, actual, goal))


def ceiling(cpu):
    """SkidJump.embedded inputs. Stop the open control at the side probes."""
    phases = [(172, -4), *product(range(172, 176), range(3))]
    for pixel, speed, (block, floor), (y, vy) in product(
            range(474, 488), range(-40, 41), ((0x23, 0x52), (0, 0x52), (0, 0)), phases):
        probe_run(cpu, 0xDCC1, pixel, speed, block, floor, y, vy,
                  (pixel + speed) % 256, floor and (block or vy >= 0))
    print("4-2 ceiling: 28350 corrections checked, 15876 open controls reached the side probes")


def feet(cpu):
    """Start after the head check. Vary its tile independently of the floor."""
    resets = controls = 0
    for pixel, y, speed, vy in product(
            range(474, 488), range(165, 176), (1, 40), (*range(128), -1, -128)):
        block = (pixel + 13*y + vy + speed) % 256
        probe_run(cpu, 0xDCF6, pixel, speed, block, 0x52, y, vy,
                  (pixel + speed + vy) % 256, vy >= 0)
        if vy >= 0:
            resets += 1
        else:
            controls += 1
    print(f"4-2 feet: {resets} resets checked, {controls} ascending controls reached side probes")


def bump(cpu):
    """Check the zero-page wrap control and the ordinary fresh-block path."""
    ram = cpu.memory
    for index in range(256):
        ram[0x9F], ram[SPEED] = 252, 2
        cpu.pc, cpu.x, cpu.p = 0xBDA2, index, cpu.UNUSED
        for _ in range(7):
            cpu.step()
        # STA $A8,X can itself target horizontal speed when X=175.
        speed = {175: 254, 247: 0}.get(index, 2)
        if (cpu.pc, ram[0x9F], ram[SPEED]) != (0xBDB1, 254 if index == 247 else 0, speed):
            raise ValueError(("bump store", index, cpu.pc, ram[0x9F], ram[SPEED]))
    # Redirect one LDX $03EE at a time to the wraparound control.
    # Collecting a coin above the block causes a second slot load.
    resets = ascending = 0
    for pixel, slot, coin, mutation in product(
            range(474, 488), range(2), (False, True), (None, 0xBE20, 0xBE3B)):
        ram[:2048] = [0] * 2048
        ram[PAGE], ram[PIXEL] = divmod(pixel, 256)
        ram[0xEB], ram[0xCE], ram[0x9F], ram[0x45] = 14, 172, 252, 1
        ram[0x754], ram[0x74E], ram[0x3EE] = 1, 2, slot
        ram[0x3EF], ram[0x65E] = 247, 0xC2 if coin else 0
        ram[0x66E], ram[0x67E], ram[0x67F] = 0x52, 0x52, 0x52
        ram[SPEED], ram[FORCE], ram[COLLISION] = 2, 173, 255
        cpu.pc, cpu.x, cpu.y, cpu.sp, cpu.p = 0xDCC1, 0, 14, 0xFD, cpu.UNUSED
        cpu.stPushWord(0x7FFF)
        ram.writes.clear()
        loads, seen = [], []
        if mutation is not None:
            if ram[mutation] != 0xEE:
                raise ValueError(("unexpected slot operand", mutation, ram[mutation]))
            ram[mutation] = 0xEF
        try:
            for _ in range(1000):
                if cpu.pc in (0xBE22, 0xBE3D, 0xBDA2):
                    loads.append((cpu.pc, cpu.x))
                if cpu.pc in (0xBDA2, 0xBDB1, 0xBD7B, 0xDCE7, 0xDCF6, ENTRY):
                    seen.append((cpu.pc, ram[0x9F], ram[SPEED]))
                if cpu.pc in (0xDD5E, 0x8000):
                    break
                cpu.step()
        finally:
            if mutation is not None:
                ram[mutation] = 0xEE
        expected_loads = [(0xBE22, 247 if mutation == 0xBE20 else slot)]
        if coin:
            expected_loads.append((0xBE3D, 247 if mutation == 0xBE3B else slot))
        index = expected_loads[-1][1]
        expected_loads.append((0xBDA2, index))
        vy = 254 if index == 247 else 0
        # X=247 also wraps STA $60,X onto $57, clearing horizontal speed.
        speed = 0 if vy else 2
        expected_seen = [(0xBDA2, 252, 2), (0xBDB1, vy, speed), (0xBD7B, vy, speed),
                         (0xDCE7, vy, speed), (0xDCF6, vy, speed)]
        if vy:
            stop = 0xDD5E, 0xFB, 0
            ascending += 1
        else:
            expected_seen.append((ENTRY, 0, 2))
            stop = 0x8000, 0xFD, 0
            resets += 1
        actual = cpu.pc, cpu.sp, ram[SPEED], ram[FORCE], ram[0x66E], ram[0x3EE]
        if loads != expected_loads or seen != expected_seen or actual != (*stop, 173, 0x23, slot ^ 1):
            raise ValueError(("fresh block", pixel, slot, coin, mutation, loads, seen, actual))
    print(f"4-2 bump: 256 indices checked, {resets} wall resets, {ascending} ascending slot controls")


def direction_run(cpu, pixel, speed, old, y, vy, force):
    ram = cpu.memory
    ram[:2048] = [0] * 2048
    ram[PAGE], ram[PIXEL] = divmod(pixel, 256)
    ram[0x71A], ram[0x71C] = divmod(pixel - 112, 256)
    ram[0x71B], ram[0x71D] = divmod(pixel - 112 + 255, 256)
    ram[0x755], ram[TIMER] = 112, 12
    ram[0xE], ram[0x1D], ram[0xB5] = 8, 1, 1
    ram[0x754], ram[0x499], ram[0x74E] = 1, 1, 2
    ram[0xCE], ram[0x9F], ram[0x45] = y, vy % 256, old
    ram[0x66E], ram[0x67E], ram[0x67F] = 0x23, 0x52, 0x52
    ram[SPEED], ram[FORCE] = speed % 256, force
    cpu.pc, cpu.x, cpu.y, cpu.sp, cpu.p = 0xB141, 0, 0, 0xFD, cpu.UNUSED
    ram.writes.clear()
    probe = wall = None
    for _ in range(1200):
        if cpu.pc == 0xDCC1:
            probe = (ram[0x45], cpu.y, ram[0xEB], ram[0xCE], ram[0x9F])
        if cpu.pc == ENTRY:
            wall = (ram[0], ram[SPEED], ram[FORCE], ram[PAGE] * 256 + ram[PIXEL])
        if cpu.pc == 0xB15D:
            break
        cpu.step()
    return cpu.pc, probe, wall, ram[SPEED], ram[FORCE], cpu.sp


def direction_collision(cpu):
    """Run the actual calls from the direction update to the return from $DC64."""
    ram = cpu.memory
    phases = [(172, -4), *product(range(172, 176), range(3))]
    count = 0
    for pixel, speed, old, (y, vy) in product(
            range(474, 488), range(-40, 41), (1, 2), phases):
        force = (pixel + speed) % 256
        side = 1 if speed > 0 else 2 if speed < 0 else old
        actual = direction_run(cpu, pixel, speed, old, y, vy, force)
        goal = (0xB15D, (side, 14, 14, y, vy % 256),
                (side, speed % 256, force, pixel), 0, force, 0xFD)
        if actual != goal:
            raise ValueError((pixel, speed, old, y, vy, actual, goal))
        count += 1
    # Redirect STA $45 to $46 on a fast move with stale leftward direction.
    # The wrong side should let the positive speed survive the collision.
    original = ram[0xB14B]
    try:
        ram[0xB14B] = 0x46
        mutated = direction_run(cpu, 481, 10, 2, 172, -4, 91)
    finally:
        ram[0xB14B] = original
    if mutated != (0xB15D, (2, 14, 14, 172, 252), (2, 10, 91, 481), 10, 91, 0xFD):
        raise ValueError(("direction mutation", mutated))
    print(f"4-2 direction through collision: {count} paths checked, mutation detected")


def check(rom):
    prg = read_rom(rom)[16:16 + 32768]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError(f"{rom}: unexpected NTSC PRG fingerprint")
    cpu = MPU(memory=Memory(prg))
    count = 0
    for case in cases():
        actual, model = observe(cpu, case), expected(case)
        if actual != model:
            raise ValueError(f"{case}: ROM {actual}, expected {model}")
        count += 1
    detected = controls(cpu)
    ceiling(cpu)
    feet(cpu)
    bump(cpu)
    direction_collision(cpu)
    print(f"{rom}: {count} ImpedePlayerMove cases matched; {detected} mutations detected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    try:
        check(args.rom)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
