# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the NTSC 4-2 block buffer from area selection through column 29."""

import argparse
import hashlib
from pathlib import Path
import random
import subprocess
import tempfile

from prove_accel import PRG_DIGEST
from raised_render import FIELDS, MPU, call, program
from replay import read_rom

INPUTS = (0xe7, 0xe8, 0x74e, *FIELDS)
SLICES = (
    (0x8e04, 0x8e19), (0x90cc, 0x90e7), (0x92db, 0x92f7), (0x93ad, 0x96f2),
    (0x98dd, 0x9957), (0x99f0, 0x99fb), (0x9a25, 0x9a69),
    (0x9b0e, 0x9bf6), (0x9c03, 0x9d80), (0xacd8, 0xacf6),
    (0xbde8, 0xbdf8), (0xc68a, 0xc692), (0xc787, 0xc7a0), (0xc7db, 0xc7df),
)


def frames(prg, pattern):
    cpu = MPU()
    m = cpu.memory
    m[0x8000:] = prg
    m[:2048] = pattern
    for p in FIELDS:
        m[p] = 255 if 0x730 <= p <= 0x732 else 0
    m[0x75f], m[0x760] = 3, 2
    call(cpu, 0x9c03, pattern)
    call(cpu, 0x9c22, pattern)
    yield [m[p] for p in INPUTS], []
    for col in range(30):
        call(cpu, 0x93fc, pattern)
        call(cpu, 0x92db, pattern)
        base = (0x500 if col < 16 else 0x5d0) + col % 16
        yield [m[p] for p in INPUTS], [m[base+16*i] for i in range(13)]


def check_clear(prg):
    cpu = MPU()
    m = cpu.memory
    m[0x8000:] = prg
    for y in range(256):
        m[:2048] = [0xa5]*2048
        call(cpu, 0x90cc, [255, 17, y, 0], fuel=14000)
        if any(m[0x500:0x6a0]) or m[0x700:0x800] != [0]*(y+1) + [0xa5]*(255-y):
            raise ValueError(("unexpected clear", y))
        if m[0x160] != 0xa5 or m[0x15f] != 0:
            raise ValueError(("stack exclusion", y))


def source(prg, *, shared=False):
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    check_clear(prg)
    reference = list(frames(prg, bytes(2048)))
    for pattern in (bytes([255])*2048, random.Random(42).randbytes(2048)):
        for i, (a, b) in enumerate(zip(reference, frames(prg, pattern), strict=True)):
            if a != b:
                raise ValueError(("unexpected RAM or register dependency", i, a, b))
    lines = [
        "import Speedrun.WallMap",
        "import Speedrun.ClearCPU",
        "namespace WallCheck",
        "open Speedrun.Warps.Skid.Draw",
        "set_option Elab.async false",
        "set_option maxRecDepth 65536",
        "set_option maxHeartbeats 5000000",
    ]
    if shared:
        lines.insert(0, "import Cartridge")
        lines.append("abbrev code := Cartridge.read")
    else:
        lines.extend(["def code (pc : Nat) : Nat :=", program(prg, SLICES), "  256"])
    for i, (cursor, tiles) in enumerate(reference):
        lines.append(f"private theorem stage{i} : render code {i} = some ({cursor},{tiles}) := by")
        if i:
            lines.append(f"  apply Speedrun.Warps.Skid.Draw.next stage{i-1}")
        lines.append("  decide +kernel")
    lines.extend([
        "theorem clear : Speedrun.Warps.RoomClear.loop code = true := by decide +kernel",
        "#print axioms clear",
        "theorem layout : Layout code := by",
        "  unfold Layout wall",
        "  rw [stage30]",
        "  rfl",
        "#print axioms layout",
        "end WallCheck",
    ])
    return "\n".join(lines)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "WallCheck.lean"
        path.write_text(source(read_rom(args.rom)[16:32784]))
        result = subprocess.run(["lake", "env", "lean", str(path)], text=True,
                                stdout=subprocess.PIPE)
        print(result.stdout, end="")
        result.check_returncode()
        if result.stdout.splitlines() != [
            "'WallCheck.clear' does not depend on any axioms",
            "'WallCheck.layout' depends on axioms: [propext]",
        ]:
            raise ValueError("unexpected Lean diagnostics or axioms")


if __name__ == "__main__":
    main()
