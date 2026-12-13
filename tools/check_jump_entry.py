# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check entries to the World NTSC jump routine, including unaligned starts.

This is a local control-flow check. Synthetic inputs stop after the JMP.
Indirect jumps through non-PRG pointers and corrupted returns need separate
arguments. py65 decimal mode stays off, as on the NES.
"""

import argparse
import hashlib
from pathlib import Path

from py65.devices.mpu6502 import MPU
from py65.disassembler import Disassembler

from check_jump_engine import Memory, trial
from check_world_store import equal
from prove_accel import PRG_DIGEST
from replay import read_rom


ENTRY, LAST = 0x8E04, 0x8E16
WATCH = range(ENTRY-2, LAST+1)
PATH = (0x8E04, 0x8E05, 0x8E06, 0x8E07, 0x8E09, 0x8E0A, 0x8E0C,
        0x8E0D, 0x8E0F, 0x8E11, 0x8E12, 0x8E14, 0x8E16)


def fixed_edges(prg):
    """Give every candidate PRG offset a chance to transfer to WATCH."""
    cpu = MPU(memory=[0]*0x8000 + list(prg))
    mem = cpu.memory
    for pc in (0xFFFA, 0xFFFC, 0xFFFE):
        dest = cpu.WordAt(pc)
        if dest in WATCH:
            yield "vector", pc, dest
    for pc in range(0x8000, 0xFFFF):
        op = mem[pc]
        cpu.pc, cpu.sp = pc, 0xFD
        if op % 32 == 16:
            flag = (cpu.NEGATIVE, cpu.OVERFLOW, cpu.CARRY, cpu.ZERO)[op >> 6]
            cpu.p = flag if op & 32 else 0
            kind = "branch"
        elif pc < 0xFFFE and op in (0x20, 0x4C, 0x6C):
            if op == 0x6C and cpu.WordAt(pc+1) < 0x8000:
                continue
            kind = {0x20: "JSR", 0x4C: "JMP", 0x6C: "indirect"}[op]
        else:
            continue
        cpu.step()
        if cpu.pc in WATCH:
            yield kind, pc, cpu.pc


def sequential(prg):
    """Include ordinary JSR returns. BRK and RTI are checked separately."""
    dis = Disassembler(MPU(memory=[0]*0x8000 + list(prg)))
    for dest in WATCH:
        for pc in range(dest-3, dest):
            size, name = dis.instruction_at(pc)
            if name.split()[0] not in ("???", "BRK", "RTI", "RTS", "JMP") and pc+size == dest:
                yield pc, dest


def brk(prg):
    cpu = MPU(memory=[0]*0x8000 + list(prg))
    cpu.pc, cpu.sp = ENTRY-1, 0xFD
    cpu.step()
    equal("BRK vector, SP and saved PC", (cpu.pc, cpu.sp, cpu.WordAt(0x1FC)),
          (0xFFF0, 0xFA, ENTRY+1))
    cpu.step()
    equal("BRK handler stops outside documented code",
          (cpu.pc, Disassembler(cpu).instruction_at(cpu.pc)[1]), (0xFFF3, "???"))
    # A synthetic RTI demonstrates why a returning BRK would matter.
    cpu.memory[cpu.pc] = 0x40
    cpu.step()
    equal("injected RTI", (cpu.pc, cpu.sp), (ENTRY+1, 0xFD))
    print("BRK at $8E03 saves $8E05, vectors to $FFF0, then $FFF3 undocumented")


def mutations(prg):
    for kind, pc, data in (
        ("vector", 0xFFFA, [5, 0x8E]),
        ("JSR", 0x9000, [0x20, 5, 0x8E]),
        ("JMP", 0x9000, [0x4C, 5, 0x8E]),
        ("indirect", 0x9000, [0x6C, 3, 0x90, 5, 0x8E]),
        ("branch", 0x8DF0, [0xD0, 19]),
        ("branch", 0x8E20, [0x10, 227]),
    ):
        changed = bytearray(prg)
        changed[pc-0x8000:pc-0x8000+len(data)] = data
        if (kind, pc, ENTRY+1) not in fixed_edges(changed):
            raise ValueError(("missed injected entry", kind, pc))
    print("six injected transfers to $8E05 detected")


def enemy_inputs(cpu, targets, verbose):
    for start, caller, expected in ((0xC882, 0xC88F, [79, 143, 207]),
                                    (0xC905, 0xC907, [63, 191])):
        for slot in range(6):
            hits = []
            for enemy in range(256):
                cpu.pc, cpu.sp, cpu.p = start, 0xFD, cpu.UNUSED
                cpu.a, cpu.x, cpu.y = 255-enemy, slot if start == 0xC905 else 0xFF, 0xFE
                cpu.memory[8], cpu.memory[0x16+slot] = slot, enemy
                for _ in range(8):
                    if cpu.pc == caller:
                        break
                    cpu.step()
                a = enemy if start == 0xC905 else max(0, enemy-20)
                equal("enemy dispatcher", (cpu.pc, cpu.a, cpu.x), (caller, a, slot))
                for _ in range(14):
                    cpu.step()
                equal("enemy destination", cpu.pc, targets[caller, a])
                if cpu.pc == ENTRY:
                    hits.append(enemy)
                if verbose:
                    print(f"${caller:04X} slot {slot} ID {enemy} A={a} -> ${cpu.pc:04X}")
            equal(f"recursive IDs for slot {slot}", hits, expected)
        print(f"${caller:04X} 6 slots x 256 IDs, recursive IDs {expected}")


def id_stores(cpu):
    for pc, end in ((0xC998, 0xC99E), (0xD9B7, 0xD9BB), (0xE02B, 0xE02F)):
        for slot in range(6):
            for a in range(256):
                cpu.pc, cpu.a, cpu.x, cpu.p = pc, a, slot, cpu.UNUSED
                cpu.memory[0x16+slot] = 0xFF
                for _ in range(3 if pc == 0xC998 else 2):
                    cpu.step()
                expected = 0 if pc == 0xC998 else a & 1
                equal(f"ID store at ${pc:04X}", (cpu.pc, cpu.memory[0x16+slot]), (end, expected))
        print(f"${pc:04X} ID store checked for 6 slots x 256 A")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--verbose", action="store_true")
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    edges = list(fixed_edges(prg))
    callers = [pc for kind, pc, dest in edges if kind == "JSR" and dest == ENTRY]
    equal("JSR count", len(callers), 18)
    equal("fixed entries", edges, [("JSR", pc, ENTRY) for pc in callers])
    print("JSRs to $8E04", [hex(pc) for pc in callers])
    steps = set(sequential(prg))
    anomalies = {(0x8E02, 0x8E05), (0x8E0B, 0x8E0D), (0x8E10, 0x8E12)}
    equal("sequential edges", steps, set(zip(PATH, PATH[1:])) | anomalies | {(0x8E01, ENTRY-1)})
    print("sequential edges", [f"${src:04X}->${dst:04X}" for src, dst in sorted(steps)])
    cpu = MPU(memory=Memory(prg))
    targets = {(pc, a): trial(cpu, pc, a)[2] for pc in callers for a in range(256)}
    if args.verbose:
        for (pc, a), dest in targets.items():
            print(f"${pc:04X} A={a} -> ${dest:04X}")
    hits = {(pc, a): dest for (pc, a), dest in targets.items() if dest in WATCH}
    expected = {(pc, a): ENTRY-1 for pc in (0x856A, 0x9743, 0xD2E5) for a in (127, 255)}
    expected.update({(0xC88F, a): ENTRY for a in (59, 123, 187, 251)})
    expected.update({(0xC907, a): ENTRY for a in (63, 191)})
    equal("dispatch entries", hits, expected)
    print(f"{len(targets)} calls, no middle entry")
    for (pc, a), dest in hits.items():
        print(f"${pc:04X} A={a} -> ${dest:04X}")
    enemy_inputs(cpu, targets, args.verbose)
    id_stores(cpu)
    brk(prg)
    mutations(prg)


if __name__ == "__main__":
    main()
