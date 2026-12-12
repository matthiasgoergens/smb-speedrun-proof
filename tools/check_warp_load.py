# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the World ROM's room setup from $8FE4 to the outer RTS at $9060.

For every table entry and both area high bits, use four synthetic RAM
fixtures across the two page sources and both page parities. Repeat
with explicit difficulty, checkpoint and task-counter boundary cases. Start with
dirty cursors, slots and warp control. Require exact agreement on all
2 KiB after the clear, before and after the pointer routine and at
the outer return, including the stack residue. Also check the clear
routine's instruction count, registers and flags through its RTS.
These are isolated 6502 runs with no interrupts or decimal arithmetic.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path
import random

from py65.devices.mpu6502 import MPU

from check_enemy_records import verify
from prove_accel import PRG_DIGEST
from replay import read_rom


# Water, ground, underground and castle. The two pointer tables list
# these groups in different orders. Keep the offsets independent of
# the code and type lookup bytes exercised by the emulator.
ROOM_COUNTS = (3, 22, 3, 6)
OBJECT_OFFSETS = (0, 3, 25, 28)
ENEMY_OFFSETS = (31, 6, 28, 0)
WARP_ROOMS = {0x40: (0xAC37, 0xA0D8), 0x41: (0xACDA, 0xA105), 0x2F: (0xA9D0, 0x9FFA)}

# Three setup instructions, STX/DEX/BPL on each page and the final RTS.
# Each byte normally takes six instructions. Page 1 adds CPY and BCS
# and skips STA for the 160 protected stack bytes.
CLEAR_COUNT = 3 + 8*3 + 1 + 6*(76 + 7*256) + 2*256 - 160


def predict_clear(ram, sp):
    ram[0x100+sp-1:0x100+sp+1] = [0xE8, 0x8F]  # JSR at $8FE6
    ram[:0x160] = [0] * 0x160
    ram[0x200:0x74C] = [0] * (0x74C - 0x200)


def predict_page(ram, sp):
    page = ram[0x751] if ram[0x752] else ram[0x75B]
    ram[0x780:0x7A2] = [0] * 34
    ram[0x71A:0x71F] = [page, page, 0, 255, 11]
    ram[0x720:0x722] = [32 + 4 * (page % 2), 128]
    ram[0x725] = ram[0x728] = page
    ram[0x6A0] = 16 * (page % 2)
    ram[0x730:0x733] = [255] * 3
    ram[0x100+sp-1:0x100+sp+1] = [0x09, 0x90]  # JSR at $9007


def predict_header(rom, ram, sp):
    area = ram[0x750] & 127
    kind, number = divmod(area, 32)
    ram[0x74E:0x750] = [kind, number]
    i = OBJECT_OFFSETS[kind] + number
    j = ENEMY_OFFSETS[kind] + number
    header = rom[0x9D2C+i] + 256 * rom[0x9D4E+i]
    enemy = rom[0x9CE4+j] + 256 * rom[0x9D06+j]
    if area in WARP_ROOMS:
        verify(hex(area), (header + 2, enemy), WARP_ROOMS[area])
    ram[0xE7:0xE9] = (header + 2).to_bytes(2, "little")
    ram[0xE9:0xEB] = enemy.to_bytes(2, "little")
    first, second = rom[header:header+2]
    ram[0x744 if first & 4 else 0x741] = first & 7
    ram[0x710], ram[0x715] = (first >> 3) & 7, first >> 6
    ram[0x727], ram[0x742] = second & 15, (second >> 4) & 3
    ram[0x743 if second >> 6 == 3 else 0x733] = second >> 6
    # Nested JSR at $9C25 leaves its low byte. PHA overwrites the high byte.
    ram[0x100+sp-3:0x100+sp+1] = [0x27, second, 0x31, 0x90]


class RamMismatch(ValueError):
    def __init__(self, label, differences):
        self.differences = differences
        super().__init__(label, "address, expected, actual", differences)


def predict_finish(ram):
    if ram[0x76A] or (ram[0x75F], ram[0x75C]) >= (4, 2):
        ram[0x6CC] = (ram[0x6CC] + 1) % 256
    if ram[0x75B]:
        ram[0x710] = 2
    ram[0xFB] = 128
    ram[0x774] = 1
    ram[0x772] = (ram[0x772] + 1) % 256


def check(cpu, area, fixture, boundary=False):
    rng = random.Random(0x8FE4 + fixture)
    m = cpu.memory
    m[:2048] = [rng.randrange(1, 256) for _ in range(2048)]
    m[0x750], m[0x752] = area, (0, 0, 1, 255)[fixture]
    m[0x75B], m[0x751] = (0, 255, 0, 1)[fixture], (1, 0, 254, 31)[fixture]
    if boundary:
        m[0x76A] = 0
        m[0x75F], m[0x75C] = ((3, 255), (4, 1), (4, 2), (5, 0))[fixture]
        m[0x772] = 255
    cpu.pc = 0x8FE4
    cpu.sp = sp = (0x63, 0xFD, 0xFF, 0xA5)[fixture]
    cpu.a, cpu.x, cpu.y, flags = rng.randbytes(4)
    cpu.p = (flags | cpu.UNUSED) & ~cpu.DECIMAL
    expected = m[:2048]
    cpu.step()  # LDY
    cpu.step()  # JSR
    verify("clear entry", (cpu.pc, cpu.sp), (0x90CC, sp-2))
    # CPY #$FF sets carry. DEX wraps X to $FF, setting N and clearing Z.
    status = (cpu.p | cpu.CARRY | cpu.NEGATIVE) & ~cpu.ZERO
    for stop, limit in ((0x8FE9, 20000), (0x902F, 200), (0x9032, 100), (0x9060, 24)):
        if stop == 0x8FE9:
            predict_clear(expected, sp)
        elif stop == 0x902F:
            predict_page(expected, sp)
        elif stop == 0x9032:
            predict_header(m, expected, sp)
        else:
            predict_finish(expected)
        label = f"area ${area:02X}, fixture {fixture}, {boundary=}, stop ${stop:04X}"
        for count in range(limit):
            if cpu.pc == stop:
                break
            cpu.step()
        else:
            raise ValueError((label, "instruction limit", hex(cpu.pc)))
        verify(label + " stack pointer", cpu.sp, sp)
        if expected != m[:2048]:
            differences = [(hex(i), v, m[i]) for i, v in enumerate(expected) if v != m[i]]
            raise RamMismatch(label, differences)
        if stop == 0x8FE9:
            verify(label + " clear instructions including RTS", count, CLEAR_COUNT)
            verify(label + " A/X/Y/P", (cpu.a, cpu.x, cpu.y, cpu.p), (0, 255, 255, status))


def controls(cpu):
    # Shorten the clear, erase one protected byte, discard area bit 6,
    # advance by one header byte, or write zero to $FB instead of $80.
    for address, value, target in ((0x8FE5, 0x38, 0x739), (0x90D9, 0x61, 0x160),
                                   (0x9C0A, 0x20, 0xE9), (0x9CAA, 1, 0xE7),
                                   (0x9055, 0, 0xFB)):
        check(cpu, 0xC0, 0)
        saved = cpu.memory[address]
        cpu.memory[address] = value
        try:
            check(cpu, 0xC0, 0)
        except RamMismatch as exc:
            if not any(addr == hex(target) for addr, _, _ in exc.differences):
                raise
            print(f"mutation at ${address:04X} detected in ${target:04X}")
        else:
            raise ValueError(f"undetected mutation at ${address:04X}")
        finally:
            cpu.memory[address] = saved


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    controls(cpu)
    for kind, count in enumerate(ROOM_COUNTS):
        for number in range(count):
            area = 32 * kind + number
            for high, fixture, boundary in product((0, 128), range(4), (False, True)):
                check(cpu, area + high, fixture, boundary)
            print(f"area ${area:02X} and ${area+128:02X} passed all eight fixtures")
    print(f"clear including RTS took {CLEAR_COUNT} instructions in all cases")


if __name__ == "__main__":
    main()
