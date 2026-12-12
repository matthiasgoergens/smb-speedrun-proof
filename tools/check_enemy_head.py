# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare the NTSC enemy parser up to its first dispatch with a record model.

Use every aligned record and terminator in the three warp rooms. Vary the
slot, page latch, difficulty and distance from the right edge across both
spawn boundaries. For transfers check both outcomes of the world comparison.
Each case must match its predicted exit, ID where applicable, page and
transfer state, and preserve all unrelated RAM. Compare the registers,
flags and selected RAM at the first exit with Lean's Selector.execute.
These isolated CPU fixtures need not be reachable by controller input.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path
import subprocess

from py65.devices.mpu6502 import MPU

from check_enemy_records import (
    FALLBACK, OFFSET, PAGE_SELECT, PARSE, POINTER, PRIMARY, RETURN, SECONDARY, STORE_ID,
    enemy_address, run_counted, verify,
)
from prove_accel import PRG_DIGEST
from replay import read_rom


SLOT_REJECT, PAGE, GROUP = 0xC163, 0xC19F, 0xC71B
TRANSFER, SKIP_THREE, SKIP_TWO = 0xC24D, 0xC25B, 0xC25E
EXITS = {SLOT_REJECT, PAGE, GROUP, TRANSFER, SKIP_THREE, SKIP_TWO, STORE_ID, FALLBACK}
ROOMS = {0x40: 0xA0D8, 0x41: 0xA105, 0x2F: 0x9FFA}
BASE_PAGE = 0x37
WATCH = (OFFSET, PAGE_SELECT, 0x073A, POINTER, POINTER+1, 0x06D6, 0x0750, 0x0751, 6, 7,
         *(base+j for base in (0x6E, 0x87, 0xB6, 0xCF) for j in range(6)))


def predict(first, second, slot, distance, latch, primary, secondary):
    row, enemy = first % 16, second % 64
    if first == 0xFF:
        return FALLBACK, None
    if slot == 5 and row != 14 and enemy != 0x2E:
        return SLOT_REJECT, None
    if row == 15 and not latch and second < 128:
        return PAGE, None
    if distance > 48:
        return FALLBACK, None
    if row == 14:
        return TRANSFER, None
    if distance < 0 or (second & 0x40 and not secondary):
        return SKIP_TWO, None
    if 0x37 <= enemy < 0x3F:
        return GROUP, enemy
    return STORE_ID, 2 if enemy == 6 and primary else enemy


def check(cpu, area, offset, slot, distance, latch, primary, secondary, world, fixtures=None):
    m = cpu.memory
    ptr = ROOMS[area]
    first, second, third = m[ptr+offset:ptr+offset+3]
    exit_pc, enemy = predict(first, second, slot, distance, latch, primary, secondary)
    # Choose the right edge after allowing for any page advance on this record.
    advance = int(second >= 128 and latch == 0)
    position = 256 * (BASE_PAGE + advance) + (first & 0xF0)
    right = position - distance
    m[:2048] = [0xA5] * 2048
    m[8], m[15+slot] = slot, 0
    m[POINTER:POINTER+2] = [ptr % 256, ptr // 256]
    m[0x071B], m[0x071D] = divmod(right, 256)
    m[OFFSET:PAGE_SELECT+1] = [offset, BASE_PAGE, latch]
    m[PRIMARY], m[SECONDARY], m[0x075F] = primary, secondary, world
    m[0x0750:0x0752] = [0xFF, 0xFF]
    before = m[:2048]
    label = (area, offset, slot, distance, latch, primary, secondary, world)
    actual, steps = run_counted(cpu, PARSE, EXITS, x=slot, limit=96)
    verify(label, (actual, cpu.x, cpu.sp), (exit_pc, slot, 0xFB))
    if enemy is not None:
        verify(label, cpu.a, enemy)

    # run() pushes this word just before the first instruction.
    before[0x1FC:0x1FE] = (RETURN-1).to_bytes(2, "little")
    if fixtures is not None:
        # Encode entry RAM as exceptions to the $A5 fill.
        ram = [item for a, b in enumerate(before) if b != 0xA5 for item in (a, b)]
        flags = [int(bool(cpu.p & bit)) for bit in (cpu.CARRY, cpu.ZERO, cpu.NEGATIVE)]
        result = [cpu.a, cpu.y, *flags, *(m[a] for a in WATCH)]
        fixtures.append([actual, slot, steps, *result, *ram])
    # Ignore temporary position calculations and check all unrelated RAM.
    if first != 0xFF and actual != SLOT_REJECT:
        before[6:8] = m[6:8]
        before[0x073A] = second % 64 if actual == PAGE else BASE_PAGE + advance
        before[PAGE_SELECT] = latch + advance
        if actual != PAGE:
            for base in (0x6E, 0x87, 0xB6, 0xCF):
                before[base+slot] = m[base+slot]
        if actual == TRANSFER and third // 32 == world:
            before[0x0750:0x0752] = [second, third % 32]
    if before != m[:2048]:
        changes = [(hex(i), v, m[i]) for i, v in enumerate(before) if m[i] != v]
        raise ValueError((label, "RAM differences", changes))
    return actual, cpu.a if actual in (STORE_ID, GROUP) else None


def controls(cpu, area, offset):
    # On the same row-E record, misclassify the behind-camera or in-range
    # branch separately. Also redirect a page increment into the enemy cursor.
    for addr, value, distance in ((0xC1C5, 13, -1), (0xC1E2, 0xD0, 0), (0xC187, 0x39, 0)):
        m = cpu.memory
        original = m[addr]
        case = (cpu, area, offset, 0, distance, 0, 0, 1, 0)
        check(*case)
        m[addr] = value
        try:
            check(*case)
        except ValueError as exc:
            print(f"mutation detected at ${addr:04X}", exc)
        else:
            raise ValueError(f"undetected mutation at ${addr:04X}")
        finally:
            m[addr] = original


def compare_lean(prg, records, observed, fixtures):
    inputs = [(ROOMS[area], i) for area, i in records]
    template = Path(__file__).with_name("enemy-head.lean.in").read_text()
    source = template.format(code=list(prg[0x4144:0x425E]), data=list(prg[0x1FFA:0x2133]),
                             records=inputs)
    # One negative control per register, flag and cursor, then try to
    # accept a later stop instead of the first one on a transfer.
    first = next(row for row in fixtures if row[0] == TRANSFER)
    negative = []
    for index in range(3, 9):
        bad = first.copy()
        bad[index] ^= 1
        negative.append(bad)
    for delta in (-1, 1):
        negative.append([*first[:2], first[2]+delta, *first[3:]])
    # JMP at $C24D takes one instruction to $C25B with unchanged
    # registers. Only the earlier-exit test should reject this case.
    negative.append([SKIP_THREE, first[1], first[2]+1, *first[3:]])
    rows = "\n".join(" ".join(map(str, row)) for row in fixtures + negative)
    template = Path(__file__).with_name("enemy-selector.lean.in").read_text()
    source += template.format(watch=list(WATCH), exits=sorted(EXITS), rows=rows)
    result = subprocess.run(["lake", "env", "lean", "--stdin"], input=source, text=True,
                            stdout=subprocess.PIPE, check=True)
    allowed = set()
    lines = result.stdout.splitlines()
    for line in lines[:-1]:
        ptr, offset, pc, enemy = map(int, line.split())
        if pc not in EXITS or (pc in (STORE_ID, GROUP)) != (enemy < 256):
            raise ValueError(("bad Lean handoff", line))
        allowed.add((ptr, offset, pc, enemy))
    if observed - allowed:
        raise ValueError(("observed outside Lean projection", sorted(observed - allowed)))
    if allowed - observed:
        raise ValueError(("untested Lean handoffs", sorted(allowed - observed)))
    print("distinct handoffs observed", len(observed), "allowed", len(allowed))
    failures = [int(index) for index in lines[-1].split()]
    verify("Selector.execute rejected rows", failures,
           list(range(len(fixtures)+1, len(fixtures)+len(negative)+1)))
    print("selector fixtures", len(fixtures), "rejected controls", len(negative))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC")
    cpu = MPU(memory=[0] * 0x8000 + list(prg))
    m = cpu.memory
    totals = Counter()
    records = []
    observed = set()
    fixtures = []
    print("area offset slot distance latch primary secondary world pc id steps a y c z n",
          *(f"ram_{a:04X}" for a in WATCH))
    for area, ptr in ROOMS.items():
        verify("enemy pointer", enemy_address(m, area), ptr)
        offset = 0
        while offset < 256:
            first, second, third = m[ptr+offset:ptr+offset+3]
            transfer = first % 16 == 14
            records.append((area, offset))
            worlds = (third // 32, (third // 32 + 1) % 8) if transfer else (0,)
            for case in product(range(6), (-1, 0, 48, 49), (0, 1, 255), range(2), range(2), worlds):
                pc, enemy = check(cpu, area, offset, *case, fixtures=fixtures)
                totals[pc] += 1
                observed.add((ptr, offset, pc, 256 if enemy is None else enemy))
                print(f"{area:02X}", offset, *case, f"{pc:04X}", enemy,
                      *fixtures[-1][2:8+len(WATCH)])
            if first == 0xFF:
                break
            offset += 3 if transfer else 2
        else:
            raise ValueError(("unterminated stream", area))
    compare_lean(prg, records, observed, fixtures)
    verify("exit coverage", set(totals), EXITS - {SKIP_THREE})
    controls(cpu, *next((area, i) for area, i in records
                        if m[ROOMS[area]+i] % 16 == 14 and m[ROOMS[area]+i+1] >= 128))
    print("records including terminators", len(records), "cases", totals.total())
    print("exits", {f"{pc:04X}": totals[pc] for pc in sorted(EXITS)})


if __name__ == "__main__":
    main()
