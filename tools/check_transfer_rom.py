# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare Lean transfer facts from stdin with isolated NTSC ROM execution."""

import argparse
import hashlib
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from replay import read_rom


PRG_DIGEST = "5374abb64cfb9b5d961856c60166cedc55859164cf2b8867730e144fa2bdd594"
INITIALIZE_AREA = 0x8FE4
INITIALIZE_MEMORY = 0x90CC
INIT_BYTE = 0x90D4
END_PAGE = 0x90E3
SIDE_ENTRY = 0xDDBB
VERTICAL_ENTRY = 0xDEE8
CHANGE_AREA = 0xB20B
CAT = 0x06DE
MIRROR_PPU_CTRL = 0x0778
PPU_CTRL = 0x2000
RETURN = 0x8000


def begin(cpu, entry):
    cpu.pc = entry
    cpu.sp = 0xFD
    cpu.p = cpu.UNUSED
    cpu.stPushWord(RETURN - 1)


def call(cpu, entry):
    begin(cpu, entry)
    for _ in range(64):
        cpu.step()
        if cpu.pc == RETURN and cpu.sp == 0xFD:
            return
    raise ValueError(f"routine at ${entry:04x} failed to return")


def memory_clear(cpu):
    ram = cpu.memory
    ram[:0x800] = [0xA5] * 0x800
    # Execute InitializeArea's real LDY and JSR. The return PC is the
    # instruction immediately following that JSR, rather than RETURN.
    cpu.pc = INITIALIZE_AREA
    cpu.sp = 0xFD
    cpu.p = cpu.UNUSED
    cpu.step()
    cpu.step()
    if cpu.pc != INITIALIZE_MEMORY or cpu.y != 0x4B:
        raise ValueError("InitializeArea did not call InitializeMemory with Y=$4B")
    saved_stack = ram[0x160:0x200]
    start_cycles = cpu.processorCycles
    iteration = None
    rows = []
    for _ in range(20000):
        if cpu.pc == INIT_BYTE:
            iteration = cpu.x, cpu.y, cpu.processorCycles
        cpu.step()
        if iteration is not None and cpu.pc in (INIT_BYTE, END_PAGE):
            page, y, start = iteration
            value = ram[page * 256 + y]
            expected = saved_stack[y - 0x60] if page == 1 and y >= 0x60 else 0
            if value != expected:
                raise ValueError(f"unexpected RAM clear at ${page:02x}{y:02x}")
            rows.append(("iteration", page, y, cpu.processorCycles - start))
            iteration = None
        if cpu.pc == INITIALIZE_AREA + 5:
            if cpu.sp != 0xFD or iteration is not None:
                raise ValueError("InitializeMemory did not restore the caller's stack")
            if ram[0x160:0x200] != saved_stack or ram[0x074C:0x0800] != [0xA5] * 0xB4:
                raise ValueError("InitializeMemory modified preserved RAM")
            cycles = cpu.processorCycles - start_cycles
            if cycles <= 29781:
                raise ValueError("RAM clear does not exceed the longest NTSC video frame")
            return rows, cycles
    raise ValueError("InitializeMemory did not return")


def side_timer(cpu, x, page, initial):
    ram = cpu.memory
    ram[0x1D] = 0  # Grounded.
    ram[0x33] = 1  # Facing right.
    ram[0x86] = x
    ram[0x071A] = page
    ram[CAT] = initial
    ram[0x0E] = 8
    ram[0x03C4] = 0
    cpu.a = 0x6C  # Side pipe's lower metatile.
    call(cpu, SIDE_ENTRY)
    if ram[0x0E] != 2:
        raise ValueError(f"side entry did not select engine 2 at x={x}, page={page}")
    return ram[CAT]


def down_timer(cpu):
    ram = cpu.memory
    ram[0x0B] = 4
    ram[0x00], ram[0x01] = 0x11, 0x10
    ram[0x06D6] = 0  # Ordinary pipe, rather than a warp zone.
    ram[CAT] = 0xA5
    ram[0x0E] = 8
    call(cpu, VERTICAL_ENTRY)
    if ram[0x0E] != 3:
        raise ValueError("down entry did not select engine 3")
    return ram[CAT]


def delay(cpu, byte, alternate):
    ram = cpu.memory
    ram[CAT] = byte
    ram[0x0752] = 0
    ram[0x0774] = 0
    ram[0x0772] = 3
    ram[0x0722] = 1
    cpu.y = alternate
    for ticks in range(1, 257):
        call(cpu, CHANGE_AREA)
        if ram[CAT] != (byte - ticks) % 256:
            raise ValueError(f"incorrect ChangeAreaTimer decrement from {byte}, tick {ticks}")
        observed = ram[0x0752], ram[0x0774], ram[0x0772], ram[0x0722]
        expired = ram[CAT] == 0
        if observed != ((alternate, 1, 0, 0) if expired else (0, 0, 3, 1)):
            raise ValueError(f"incorrect area-change side effects from {byte}, tick {ticks}")
        if expired:
            return ticks
    raise ValueError(f"ChangeAreaTimer did not expire from {byte}")


def nmi_masking(cpu):
    ram = cpu.memory
    vector = ram[0xFFFA] + 256 * ram[0xFFFB]
    if vector != 0x8082:
        raise ValueError(f"unexpected NMI vector ${vector:04x}")
    for value in range(256):
        ram[MIRROR_PPU_CTRL] = value
        ram[PPU_CTRL] = 0x80
        cpu.pc = vector
        cpu.sp = 0xFD
        for _ in range(5):
            cpu.step()
        if (ram[MIRROR_PPU_CTRL], ram[PPU_CTRL]) != (value & 0x7F, value & 0x7E):
            raise ValueError(f"NMI prologue failed to mask ${value:02x}")
        cpu.pc = 0x8168
        for _ in range(3):
            cpu.step()
        if ram[PPU_CTRL] != value & 0x7F:
            raise ValueError("pre-dispatch PPU_CTRL store re-enabled NMI")
        cpu.pc = 0x8178
        for _ in range(4):
            cpu.step()
        if cpu.pc != 0x8181 or cpu.sp != 0xFD or ram[PPU_CTRL] != value | 0x80:
            raise ValueError("NMI epilogue did not re-enable NMI before RTI")


def check(rom, model):
    prg = read_rom(rom)[16:16 + 32768]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError(f"{rom}: unexpected NTSC PRG fingerprint")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rows, cycles = memory_clear(cpu)
    if len(rows) != 1868:
        raise ValueError(f"expected 1868 RAM clear iterations, observed {len(rows)}")
    expected = [*rows, ("routine", cycles)]
    for page in (0, 1):
        for x in range(256):
            timer = side_timer(cpu, x, page, 0)
            preloaded = side_timer(cpu, x, page, 0xA5)
            if preloaded != (timer if x & 0x0F else 0xA5):
                raise ValueError(f"side timer did not handle preloaded CAT at x={x}, page={page}")
            expected.append(("timer", x, page, timer))
    expected.append(("down", down_timer(cpu)))
    for byte in range(256):
        measured = delay(cpu, byte, 1)
        if delay(cpu, byte, 2) != measured:
            raise ValueError(f"delay from {byte} depends on alternate entrance")
        expected.append(("delay", byte, measured))
    nmi_masking(cpu)

    row_lengths = {"iteration": 4, "routine": 2, "timer": 4, "down": 2, "delay": 3}
    observed = {}
    iterations = []
    for number, line in enumerate(model, start=1):
        words = line.split()
        if not words or row_lengths.get(words[0]) != len(words):
            raise ValueError(f"stdin line {number}: malformed transfer fact")
        record = words[0], *map(int, words[1:])
        key, value = record[:-1], record[-1]
        if key in observed:
            raise ValueError(f"stdin line {number}: duplicate Lean row {key}")
        observed[key] = value
        if words[0] == "iteration":
            iterations.append(key)
    for record in expected:
        key, measured = record[:-1], record[-1]
        said = observed.pop(key, None)
        if said != measured:
            raise ValueError(f"{key}: ROM gives {measured}, Lean gives {said}")
    if observed:
        raise ValueError(f"unexpected Lean row {next(iter(observed))}")
    if iterations != [row[:-1] for row in rows]:
        raise ValueError("Lean RAM clear iterations are not in ROM execution order")
    print(f"{rom}: {len(expected)} Lean rows matched, RAM clear {cycles} CPU cycles, "
          "NMI mask/store/restore checks passed for all 256 mirror values")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    try:
        check(args.rom, sys.stdin)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
