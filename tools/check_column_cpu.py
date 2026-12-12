# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Differential test of the projected Lean column CPU against py65."""

import argparse
from collections import Counter
import hashlib
from pathlib import Path
import subprocess
import tempfile

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from raised_render import FIELDS, program
from replay import read_rom


class TrackedRAM(list):
    """Record the last changed byte, ignoring stack traffic."""

    change = None
    known = None

    def __setitem__(self, key, value):
        if self.known is not None and isinstance(key, int) and not 256 <= key < 512:
            if key not in self.known or self[key] != value:
                self.change = (key, value)
            self.known.add(key)
        super().__setitem__(key, value)


def trace(cpu, entry):
    m = cpu.memory
    cpu.pc = entry
    for _ in range(2300):
        yield (cpu.pc, cpu.a, cpu.x, cpu.y, int(bool(cpu.p & cpu.ZERO)),
               int(bool(cpu.p & cpu.NEGATIVE)), int(bool(cpu.p & cpu.CARRY)), 253-cpu.sp)
        if m[cpu.pc] == 0x60 and cpu.sp == 253:
            return
        m.change = None
        cpu.step()
        if m.change is not None:
            yield ("W", *m.change)
    raise ValueError(("py65 exhausted", entry, cpu.pc))


def reference(prg):
    cpu = MPU(memory=TrackedRAM([0]*65536))
    m = cpu.memory
    m[0x8000:] = prg
    cursor = [16, 7, 0, 6, 7, 0, 0, 0, 0, 0, 0, 0, 255, 255, 255, 3, 0, 0, 0]
    for col in range(112, 153):
        next_cursor = None
        for slot in range(6 if col in (115, 122, 132, 142, 152) else 1):
            yield ("C", col, slot)
            cpu.sp, cpu.a, cpu.x, cpu.y, cpu.p = 253, 0, 0, 0, cpu.UNUSED
            m.known = None
            m[:2048] = [0]*2048
            m[0xe7:0xe9] = [252, 163]
            m[0x74e], m[0x75f], m[0x760] = 3, 7, 3
            m[15:15+slot] = [1]*slot
            for i, v in zip(FIELDS, cursor, strict=True):
                m[i] = v
            m.known = {*FIELDS, 0xe7, 0xe8, 0x74e, 0x75f, 0x760}
            if col in (115, 122, 132, 142, 152):
                m.known.update(range(15, 15+min(slot+1, 5)))
            yield from trace(cpu, 0x93fc)
            yield from trace(cpu, 0x92db)
            after = [m[i] for i in FIELDS]
            if next_cursor is not None and next_cursor != after:
                raise ValueError(("slot-dependent cursor", col, slot))
            next_cursor = after
        cursor = next_cursor


def check(prg):
    template = Path(__file__).with_name("column-trace.lean.in").read_text()
    with tempfile.TemporaryDirectory() as directory:
        source = Path(directory) / "Trace.lean"
        source.write_text(template.replace("{columnCode}", program(prg)))
        result = subprocess.run(["lake", "env", "lean", "--run", str(source)],
                                stdout=subprocess.PIPE, text=True)
        if result.returncode:
            print(result.stdout[-2048:])
            result.check_returncode()
    counts = Counter()
    for n, (row, expected) in enumerate(zip(result.stdout.splitlines(), reference(prg), strict=True)):
        if row != " ".join(map(str, expected)):
            raise ValueError(("trace mismatch", n, row, expected))
        counts[expected[0] if isinstance(expected[0], str) else "instructions"] += 1
    print("columns and slot cases", counts["C"], "instructions", counts["instructions"],
          "changed writes", counts["W"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    data = read_rom(args.rom)[16:32784]
    if hashlib.sha256(data).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    check(data)
