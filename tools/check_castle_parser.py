# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare the Lean object classifier with both py65 parser paths."""

import argparse
import contextlib
import hashlib
import os
from pathlib import Path
import subprocess
import sys
import tempfile

from check_world_store import MPU, PRG_DIGEST, read_rom
from prove_global import check_cartridge


def lean_data(prg):
    with tempfile.TemporaryDirectory() as tmp:
        directory = Path(tmp)
        with contextlib.redirect_stdout(sys.stderr):
            check_cartridge(prg, directory)
        source = directory / "Keys.lean"
        source.write_text("""import Cartridge
import Speedrun.CastleParser
open Speedrun.Warps.CastleRender
def main : IO Unit := do
  for a in [0:16] do
    for b in [0:256] do
      IO.println ((key Cartridge.read a b).getD 257)
  for v in [0:256] do
    IO.println (target Cartridge.read v)
""")
        env = os.environ.copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [tmp, env.get("LEAN_PATH")]))
        result = subprocess.run(["nice", "ionice", "-c", "3", "lake", "env", "lean",
                                 "--run", str(source)], env=env, capture_output=True,
                                text=True, check=True)
        data = list(map(int, result.stdout.splitlines()))
        assert len(data) == 4096+256 and max(data[:4096]) == 256
        return data[:4096], data[4096:]


def run(cpu, a, b, new, offset):
    m = cpu.memory
    slot = (a+b) % 3
    cpu.pc, cpu.p, cpu.sp = 0x9595, cpu.UNUSED, 255
    cpu.x, cpu.y, cpu.a = slot, offset if new else offset ^ 128, b
    m[0x400+offset], m[0x400+(offset+1) % 256] = a, b
    m[0xe7], m[0xe8], m[8] = 0, 4, slot
    m[0x72a] = m[0x725] = m[0x728] = 0
    m[0x726] = a >> 4
    m[0x730:0x733] = [a, b, a ^ b]
    m[0x730+slot] = 255 if new else 0
    m[0x72d+slot] = offset ^ 128 if new else offset
    m[0x72c] = offset if new else offset ^ 128
    if new:
        cpu.pc = 0x9511
        for _ in range(4):
            cpu.step()
        assert cpu.pc == (0x9565 if a == 0xfd else 0x951a)
        assert cpu.y == offset
        # Resume at the parser call with a matching page and column.
        cpu.pc = 0x9595
    before = m[0x72c], m[0x72d+slot]
    statuses = m[0x730:0x733]
    classified = 256
    for _ in range(100):
        if cpu.pc == 0x959f:
            assert cpu.y == offset
        if cpu.pc == 0x9616:
            assert m[0x72c] == before[0] and m[0x730:0x733] == statuses
            assert cpu.x == m[8] == slot
            classified = (cpu.a+m[7]) % 256
        if cpu.pc in (0x9588, 0x9635):
            assert (m[0x72c], m[0x72d+slot]) == before
            return 256, -1, *before, classified
        if cpu.pc == 0x9664:
            assert m[0x72d+slot] == offset
            assert m[0x72c] == ((offset+2) % 256 if new else before[0])
            index = cpu.a
            for _ in range(14):
                cpu.step()
            return index, cpu.pc, m[0x72c], m[0x72d+slot], classified
        cpu.step()
    raise AssertionError((a, b, new, hex(cpu.pc)))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    prg = read_rom(parser.parse_args().rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("Expected World PRG")
    keys, targets = lean_data(prg)
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    for v, expected in enumerate(targets):
        cpu.pc, cpu.sp, cpu.a = 0x9664, 255, v
        for _ in range(14):
            cpu.step()
        assert cpu.pc == expected, (v, cpu.pc, expected)
    assert [i for i, dest in enumerate(targets) if dest == 0x9806] == [18, 146]

    print("a\tb\tnew\toffset\tindex\ttarget\tcurrent\tsaved\tclassified")
    for a in range(256):
        for b in range(256):
            expected = 256 if a == 0xfd else keys[(a % 16)*256+b]
            for new in (False, True):
                even = (a ^ b) & 254
                for offset in (even, even+1):
                    row = run(cpu, a, b, new, offset)
                    print(a, b, int(new), offset, *row, sep="\t")
                    target = -1 if expected == 256 else targets[expected]
                    assert row[:2] == (expected, target) and row[-1] == expected, (
                        a, b, new, offset, row, expected, target)


if __name__ == "__main__":
    main()
