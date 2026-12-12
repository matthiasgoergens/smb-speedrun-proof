"""Kernel-check two isolated 6502 routines using a locally supplied NTSC PRG."""

import argparse
import hashlib
from pathlib import Path
import subprocess
import tempfile

from replay import read_rom


PRG_DIGEST = "5374abb64cfb9b5d961856c60166cedc55859164cf2b8867730e144fa2bdd594"


def source(prg):
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected the World NTSC PRG")
    # Literal table entries avoid expensive array reduction on indexed reads.
    lookup = [
        f"if pc = {addr} then {prg[addr - 0x8000]} else"
        for addr in range(0xB440, 0xB44A)
    ]
    code = list(prg[0x351C:0x35CC])
    lookup.append(f"if 0xb51c ≤ pc ∧ pc < 0xb5cc then (#{code} : Array Nat)[pc-0xb51c]! else")
    lookup.append("256")  # Invalid opcode outside the extracted ranges.
    template = Path(__file__).with_name("selector-proof.lean.in").read_text()
    return template.replace("__ROM__", "\n  ".join(lookup))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:16 + 32768]
    with tempfile.TemporaryDirectory(prefix="smb-selector-") as directory:
        path = Path(directory) / "SelectorProof.lean"
        path.write_text(source(prg))
        result = subprocess.run(
            ["nice", "ionice", "-c", "3", "lake", "env", "lean", str(path)],
            text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        )
        print(result.stdout, end="")
        result.check_returncode()
        for name in ("animation", "selector", "animationModel", "selectorModel"):
            expected = f"'{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
            if expected not in result.stdout.splitlines():
                raise ValueError(f"missing or unexpected axiom report for {name}")


if __name__ == "__main__":
    main()
