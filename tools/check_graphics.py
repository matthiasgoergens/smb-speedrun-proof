# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise Graphics.storeAt on generated NTSC collision handler calls."""

import argparse
from collections import Counter
from dataclasses import asdict, replace
import hashlib
import json
from pathlib import Path

from check_head_writes import HEAD, COIN, Memory, MPU, bounded_cases, execute
from prove_accel import PRG_DIGEST
from replay import read_rom


def check(offset, writes):
    failures = []
    charged = 0
    for pc, bus, physical, value, index in writes:
        if 0x8AD0 <= pc <= 0x8B02 and index not in (("Y", 65), ("Y", offset + 1)):
            failures.append((pc, "draw", offset, index))
        if pc == 0xBC43 and (index != ("Y", offset) or offset == 5):
            failures.append((pc, "blank", offset, index))
        if pc in (0x8F28, 0x8F2E, 0x8F34, 0x8F4A, 0x8F55):
            if index[0] != "X" or index[1] > offset + 6:
                failures.append((pc, "X", offset, index))
        charge = {0x863F: 10, 0x8F5B: 9}.get(pc, 0)
        charged += charge
        if physical == 0x300:
            if not charge or value > offset + charge:
                failures.append((pc, "cursor", offset, value))
            offset = value
    return offset, charged, failures


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("observations", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    for pc, index, value in [(0x8AD0, ("Y", 67), 0), (0x8F55, ("X", 73), 0),
                             (0x863F, None, 11), (0xBC43, ("Y", 5), 66)]:
        if not check(0, [(pc, 0x300, 0x300, value, index)])[2]:
            raise AssertionError("missed injected violation")
    cpu = MPU(memory=Memory(prg))
    counts = Counter()
    failed = 0
    with args.observations.open("w") as out:
        for base in bounded_cases():
            budget = {HEAD: 46, COIN: 18}[base.entry]
            for offset in (base.offset, 5, 76, 140 - budget):
                case = replace(base, offset=offset)
                _, _, writes, _ = execute(cpu, case)
                end, charged, errors = check(offset, writes)
                if end != cpu.memory[0x300] or charged > budget or end > offset + charged:
                    errors.append(("aggregate", end, cpu.memory[0x300], charged))
                counts[hex(case.entry), charged, end - offset] += 1
                failed += bool(errors)
                print(json.dumps(dict(case=asdict(case), writes=writes, errors=errors)), file=out)
    print("Counts by entry, charge and cursor delta", sorted(counts.items()))
    print(f"{failed} violations in {counts.total()} calls")
    if failed or {entry for entry, _, _ in counts} != {hex(HEAD), hex(COIN)}:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
