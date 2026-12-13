# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the NTSC ROM's victory and warp world-number writes."""

import argparse
import hashlib
from pathlib import Path

from py65.devices.mpu6502 import MPU
from py65.disassembler import Disassembler

from prove_accel import PRG_DIGEST
from replay import read_rom


WORLD, TIMER = 0x075F, 0x07A1
CONTROL, X_POS = 0x06D6, 0x86
PROGRESSION, LOAD_POINTER = 0x8461, 0x9C03
WAIT, FINAL_WORLD = 0x8486, 0x8487
WARP, WARP_CONTINUATION, NO_WARP = 0xDF0C, 0xDF29, 0xDF4A
ROWS = {
    1: (36, 5, 36),
    2: (8, 7, 6),
    4: (4, 3, 2),
    5: (36, 5, 36),
    6: (8, 7, 6),
}


def run(cpu, start, stops):
    cpu.pc, cpu.p, cpu.sp = start, cpu.UNUSED, 0xFD
    for _ in range(24):
        if cpu.pc in stops:
            return cpu.pc
        cpu.step()
    raise ValueError(f"no expected continuation from ${start:04x}, stopped at ${cpu.pc:04x}")


def equal(label, actual, expected):
    if actual != expected:
        raise ValueError(f"{label}: got {actual!r}, expected {expected!r}")


def incoming(cpu, dest):
    memory = cpu.memory
    dis = Disassembler(cpu)
    for pc in range(0x8000, 0xFFFF):
        op, arg = memory[pc:pc+2]
        if op + 256*arg == dest:
            yield ("pair", pc)
        if op % 32 == 16:
            # Force each conditional branch to be taken in py65.
            flag = (cpu.NEGATIVE, cpu.OVERFLOW, cpu.CARRY, cpu.ZERO)[op >> 6]
            cpu.pc, cpu.p = pc, flag if op & 32 else 0
            cpu.step()
            if cpu.pc == dest:
                yield ("branch", pc)
    for pc in range(dest-3, dest):
        size, name = dis.instruction_at(pc)
        if name != "???" and pc + size == dest:
            yield ("next", pc)


def check_edges(cpu):
    dest = 0xA61D
    equal("extra world writer", list(incoming(cpu, dest)), [])
    for pc, data, kind in ((0xA61A, [0x20], "next"), (0xA618, [0xD0, 3], "branch"),
                           (0xA630, [0xB0, 235], "branch"), (0xA620, [29, 166], "pair")):
        old = cpu.memory[pc:pc+len(data)]
        try:
            cpu.memory[pc:pc+len(data)] = data
            equal(f"{kind} mutation at ${pc:04X}", list(incoming(cpu, dest)), [(kind, pc)])
        finally:
            cpu.memory[pc:pc+len(data)] = old
    cpu.pc, cpu.p, cpu.memory[0x766] = dest, 0, 6
    cpu.step()
    equal("forced ROR", cpu.memory[0x766], 3)
    print("no incoming edge to $A61D, detected four injected edges and forced ROR")


def clear_pages(cpu):
    memory = cpu.memory
    for y in range(256):
        memory[0x700:0x800] = [0x5A] * 256
        cpu.pc, cpu.y, cpu.p = 0x90CC, y, cpu.UNUSED
        for steps in range(13000):
            if cpu.pc == 0x90E6:
                break
            cpu.step()
        equal(f"clear Y={y}", (cpu.pc, steps, memory[0x700:0x800]),
              (0x90E6, 11131 + 6*(y+1), [0]*(y+1) + [0x5A]*(255-y)))
    print("clear: all 256 starting Y values and page-seven bytes")
    for digit, signature, y in ((255, 165, 254), (9, 165, 214), (10, 165, 254), (9, 0, 254)):
        memory[0x700:0x800] = [0x5A] * 256
        memory[0x7D7:0x7DD] = [0]*5 + [digit]
        memory[0x7FF] = signature
        before = memory[0x700:0x800]
        cpu.pc, cpu.p, cpu.sp = 0x8014, cpu.UNUSED, 0xFD
        for _ in range(13000):
            if cpu.pc == 0x802E:
                break
            cpu.step()
        equal(f"boot digit={digit} signature={signature}",
              (cpu.pc, memory[0x700:0x800]), (0x802E, [0]*(y+1) + before[y+1:]))
        print(f"boot digit={digit} signature={signature} cleared through ${0x700+y:04X}")


def progression(cpu, world, timer):
    memory = cpu.memory
    memory[WORLD], memory[TIMER] = world, timer
    reset = (0x0760, 0x075C, 0x0772)
    for address in reset:
        memory[address] = 0xA5
    pc = run(cpu, PROGRESSION, {LOAD_POINTER, WAIT, FINAL_WORLD})
    writable = timer == 0 and world < 7
    expected_pc = WAIT if timer else FINAL_WORLD if world >= 7 else LOAD_POINTER
    equal(f"progression world={world} timer={timer}",
          (pc, memory[WORLD], tuple(memory[a] for a in reset)),
          (expected_pc, world + int(writable), (0 if writable else 0xA5,) * 3))
    if writable:
        # The routine reached the destination via JSR, with its return address on the stack.
        equal("progression JSR", (cpu.sp, memory[0x01FC], memory[0x01FD]), (0xFB, 0x7D, 0x84))


def warp(cpu, control, x_pos):
    memory = cpu.memory
    memory[WORLD], memory[CONTROL], memory[X_POS] = 0xA5, control, x_pos
    pc = run(cpu, WARP, {WARP_CONTINUATION, NO_WARP})
    if control:
        pipe = int(x_pos >= 0x60) + int(x_pos >= 0xA0)
        world = ROWS[control][pipe] - 1
        expected = WARP_CONTINUATION, world, world
    else:
        expected = NO_WARP, 0xA5
    actual = (pc, memory[WORLD], cpu.y) if control else (pc, memory[WORLD])
    equal(f"warp control={control} x={x_pos}", actual, expected)


def controls(cpu):
    for address, replacement, label, check in (
        (0x846A, 8, "final-world guard", lambda: progression(cpu, 7, 0)),
        (0x8479, 0x5E, "progression target", lambda: progression(cpu, 0, 0)),
        (0xDF19, 0x61, "pipe boundary", lambda: warp(cpu, 2, 0x60)),
        (0xDF27, 0x5E, "warp target", lambda: warp(cpu, 4, 0)),
    ):
        check()
        original = cpu.memory[address]
        cpu.memory[address] = replacement
        try:
            check()
        except ValueError as error:
            print(f"mutation detected ({label}): {error}")
        else:
            raise ValueError(f"mutation was not detected: {label}")
        finally:
            cpu.memory[address] = original


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path, help="local NTSC .nes image or ZIP")
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    cpu = MPU(memory=[0] * 0x8000 + list(prg))
    check_edges(cpu)
    clear_pages(cpu)
    for world in range(256):
        for timer in range(256):
            progression(cpu, world, timer)
    print("progression: all 65,536 world and timer pairs, 7 calls to area-pointer loader")
    for control in (0, *ROWS):
        for x_pos in range(256):
            warp(cpu, control, x_pos)
        print(f"warp control {control}: all 256 X bytes, "
              f"{ROWS[control] if control else 'no world store'}")
    controls(cpu)


if __name__ == "__main__":
    main()
