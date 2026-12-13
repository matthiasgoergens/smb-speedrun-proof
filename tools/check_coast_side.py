# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Sweep isolated NTSC background collisions in the first 4-2 wall.

Take the map from Maru's frame 6783 in QuickNES.
Vary position, movement direction and vertical speed with horizontal
speed byte zero. Use the cleared map (0), an added
solid tile (1) and the original map with the coin still present (2).
The prescribed states need not be reachable by controller inputs.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path
import tempfile

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_movie, read_rom, replay


def snapshot(core, rom, maru):
    pads = read_movie(maru, rom)[2:6783+2]
    ram = None

    def record(frame, view):
        nonlocal ram
        if frame == 6783:
            ram = bytes(view)

    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "game.nes"
        path.write_bytes(rom)
        for _ in replay(core, path, rom, pads, after_frame=record):
            pass
    if (ram is None or 256*ram[0x6d]+ram[0x86] != 466 or ram[0xce] != 126
            or ram[0x67d] != 0xc2 or any(ram[0x61d:0x67d:16])):
        raise ValueError("unexpected frame 6783")
    return ram


def collision(cpu, ram, layout, x, direction, vy, y, *, trace=False):
    m = cpu.memory
    m[:2048] = ram
    if layout != 2:
        m[0x67d] = 0
    if layout == 1:
        m[0x65d] = 0x52
    m[0x86], m[0x45], m[0x9f], m[0xce], m[0x57] = x-256, direction, vy, y, 0
    cpu.pc, cpu.sp, cpu.x, cpu.p = 0xdc64, 0xfd, 0, cpu.UNUSED
    cpu.stPushWord(0x7fff)
    origin = "none"
    for _ in range(1500):
        if cpu.pc == 0xdd41:
            origin = "foot"
        elif cpu.pc == 0xddff:
            origin = "side"
        if cpu.pc == 0x8000 and cpu.sp == 0xfd:
            dx = 256*m[0x6d]+m[0x86]-x
            return (dx, origin) if trace else dx
        cpu.step()
    raise ValueError(("background collision", hex(cpu.pc), cpu.sp))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("core", "rom", "maru"):
        parser.add_argument(name, type=Path)
    parser.add_argument("--approach", action="store_true",
                        help="check the first possible forward foot correction")
    args = parser.parse_args()
    rom = read_rom(args.rom)
    prg = rom[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    ram = snapshot(args.core, rom, args.maru)
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    if args.approach:
        heights = [y for y in range(117, 176) if y % 16 >= 5]
        for case in product((0, 2), range(461, 469), (1, 2), (0, 1, 4), heights):
            layout, x, direction, vy, y = case
            dx, origin = collision(cpu, ram, *case, trace=True)
            print(*case, dx, origin)
            if x == 461 and y == 120 and (dx, origin) != (1, "side"):
                raise ValueError(("missing side control", case, dx, origin))
            if x == 466 and dx != 0:
                raise ValueError(("unexpected example correction", case, dx))
            if x < 468 and dx > 0 and (x != 461 or origin != "side"):
                raise ValueError(("early push", case, dx))
            if x == 468 and direction == 2 and y == 126 and (dx, origin) != (1, "foot"):
                raise ValueError(("missing positive control", case, dx))
        return
    for case in product((0, 1, 2), range(469, 477), (1, 2), (0, 255), range(256)):
        layout, x, direction, vy, y = case
        dx = collision(cpu, ram, *case)
        print(*case, dx)
        if layout != 1 and direction == 1 and 72 <= y <= (183 if layout == 0 else 167) and dx > 0:
            raise ValueError(("rightward push", case, dx))
        if (layout == 1 and direction == 1 and y == 144 or
                layout != 1 and direction == 2 and vy == 0 and y == 126) and dx != 1:
            raise ValueError(("missing positive control", case, dx))


if __name__ == "__main__":
    main()
