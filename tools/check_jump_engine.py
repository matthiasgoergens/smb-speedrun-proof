# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Execute every World NTSC JSR $8E04 byte pattern with every accumulator.

These synthetic calls include out-of-table indices. Stop immediately after
the indirect jump. No caller, input or destination is assumed reachable.
"""

import argparse
import hashlib
from pathlib import Path

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


class Memory(list):
    """Observe py65's effective read addresses even when data bytes coincide."""

    def __init__(self, prg):
        super().__init__([0] * 0x8000 + list(prg))
        self.reads = []

    def __getitem__(self, addr):
        self.reads.append(addr)
        return super().__getitem__(addr)


def trial(cpu, caller, a):
    mem = cpu.memory
    label = f"JSR at ${caller:04X}, A=${a:02X}"
    ret = caller + 2
    lo = ret + (a % 128) * 2 + 1
    hi = ret if a % 128 == 127 else lo + 1
    target = mem[lo] + 256 * mem[hi]
    # Vary SP with A, including a JSR across the page-one stack boundary.
    sp = a
    mem[4:8] = [0xA5] * 4
    mem[0x100:0x200] = [0x5A] * 256
    cpu.pc, cpu.a, cpu.x, cpu.y = caller, a, 0x55, 0xAA
    cpu.sp, cpu.p = sp, cpu.UNUSED
    cpu.step()
    stack = (cpu.pc, cpu.sp, mem[0x100 + (sp-1) % 256], mem[0x100 + sp])
    if stack != (0x8E04, (sp-2) % 256, ret % 256, ret // 256):
        raise ValueError((label, "JSR stack", stack))
    loads = []
    for _ in range(12):
        pc = cpu.pc
        mem.reads.clear()
        cpu.step()
        if pc in (0x8E0D, 0x8E12):
            # LDA ($04),Y reads the table byte last in py65 1.2.0.
            loads.append(mem.reads[-1])
    pointers = mem[4:8]
    if (cpu.pc, cpu.sp, cpu.x, cpu.y, pointers) != (
            0x8E16, sp, 0x55, hi-ret, [ret % 256, ret // 256, mem[lo], mem[hi]]):
        raise ValueError((label, "pre-jump state", cpu.pc, cpu.sp, cpu.x, cpu.y, pointers))
    if loads != [lo, hi]:
        raise ValueError((label, "read addresses", loads, [lo, hi]))
    cpu.step()
    if (cpu.pc, cpu.sp) != (target, sp):
        raise ValueError((label, "indirect jump", cpu.pc, target, cpu.sp))
    return lo, hi, cpu.pc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--verbose", action="store_true", help="print each result")
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    callers = [0x8000+i for i in range(len(prg)-2) if prg[i:i+3] == b"\x20\x04\x8e"]
    if len(callers) != 18:
        raise ValueError(("caller count", callers))
    cpu = MPU(memory=Memory(prg))
    wrapped = below = absent = 0
    for caller in callers:
        results = [trial(cpu, caller, a) for a in range(256)]
        if results[:128] != results[128:]:
            raise ValueError(("inconsistent high-bit alias", caller))
        for a, (lo, hi, target) in enumerate(results):
            wrapped += hi < lo
            below += target < 0x8000
            if target == 0xA61D:
                raise ValueError(("world writer reached", caller, a))
            if args.verbose:
                print(f"${caller:04X} A=${a:02X} reads ${lo:04X} ${hi:04X} JMP ${target:04X}")
        exceptional = results[127][2]
        paired = exceptional.to_bytes(2, "little") in prg
        if not paired:
            absent += 2
        print(f"${caller:04X} wrapped A=$7F/$FF -> ${exceptional:04X}, PRG pair={paired}")
    print(f"{256*len(callers)} calls, {wrapped} wrapped, {absent} with no PRG pair, "
          f"{below} below PRG, none to $A61D")
    for pc, change in ((0x8E11, 0xEA), (0x8E17, 4)):
        original = cpu.memory[pc]
        cpu.memory[pc] = change
        try:
            trial(cpu, callers[0], 127)
        except ValueError as error:
            print(f"detected mutation at ${pc:04X}", error)
        else:
            raise ValueError(("mutation undetected", pc))
        finally:
            cpu.memory[pc] = original


if __name__ == "__main__":
    main()
