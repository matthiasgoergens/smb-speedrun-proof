# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare the linked Lean fragments with continuous NTSC player execution.

Use synthetic ordinary states in the recovery speed range. Vary the
secondary fields deterministically across the full primary grid. No
movie or emulator save state is used. Print every observation as TSV,
with packed velocities represented as unsigned 16-bit integers.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path
import subprocess
import sys
import tempfile

from py65.devices.mpu6502 import MPU

from check_bump_fall import call
from check_wall_mask import position
from prove_accel import PRG_DIGEST
from replay import read_rom


def cases():
    speeds = (5344, 5656, 5944, 6200, 6312, 6399, 6400, 6423, 6552, 6575, 7083)
    for pad, mask, state, face, prev in product(range(256), range(4), range(3), (1, 2), (0, 128)):
        index = pad + 7*mask + 5*state + 3*face + prev//128
        for timer in (index % 11, (index // 11) % 11):
            v = speeds[index % len(speeds)]
            yield pad, mask, state, face, prev, v, (0, 40)[index % 2], timer, 0, v//256
    # Pair a fresh cache with stale bytes across skid, run and fast thresholds.
    pads = [ab + lr for ab, lr in product((0, 64, 128, 192), range(4))]
    caches = (0, 10, 11, 24, 25, 32, 33, 40, 128)
    for pad, mask, state, face, prev, v, old in product(
        pads, range(4), range(3), (1, 2), (0, 128), (0, 255), caches
    ):
        yield pad, mask, state, face, prev, v, 0, 0, 0, old
    # Neutral air preserves every byte. Right refreshes it on positive speed.
    for old, pad in product(range(256), (0, 1)):
        yield pad, 3, 2, 1, 0, 255, 0, 0, 0, old
    for state, skip in product(range(3), (0, 1, 255)):
        yield 65, 3, state, 1, 0, 6400, 0, 0, skip, 25


def observe(cpu, case):
    pad, mask, state, face, prev, v, hot, timer, skip, old = case
    m = cpu.memory
    m[:2048] = bytes(2048)
    m[0x6fc], m[0x490], m[0x1d], m[0x33], m[13] = pad, mask, state, face, prev
    m[0x57], m[0x700], m[0x705] = v//256, old, v % 256
    m[0x70b] = skip
    m[0x703], m[0x783], m[14], m[0x45] = hot, timer, 8, 1
    m[0x74e], m[0x754], m[0x755], m[0xb5], m[0xce] = 1, 1, 128, 1, 144
    m[0x6d], m[0x86], m[0x400] = 1, 244, 240
    m[0x71a:0x71e] = [1, 2, 85, 84]
    cpu.sp, cpu.x, cpu.y, cpu.a, cpu.p = 0xfd, 0, 0, 0, cpu.UNUSED
    call(cpu, 0xb0e9, 0xb141)
    return position(m), 256*m[0x57]+m[0x705], m[0x33], m[0x700]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    rows = [(*case, *observe(cpu, case)) for case in cases()]
    if len(rows) != 2*12288+13824+512+9:
        raise ValueError("incomplete input grid")
    for row in rows[-521:-9]:
        if row[0] == 0:
            if row[-4:] != (128240, 255, 1, row[9]):
                raise ValueError(("unexpected coast control", row))
        elif not (256 <= row[-3] < 512 and row[-1] == 1):
            raise ValueError(("unexpected refresh control", row))
    for row in rows[-9:]:
        expected = (128240, 6400, 1, 25) if row[8] else (128640, 6628, 1, 25)
        if row[-4:] != expected:
            raise ValueError(("unexpected dispatch control", row, expected))
    with tempfile.TemporaryDirectory(prefix="pad-motion-") as directory:
        path = Path(directory) / "prg"
        path.write_bytes(prg)
        driver = Path(__file__).with_name("pad-motion.lean")
        result = subprocess.run(
            ["nice", "ionice", "-c", "3", "lake", "env", "lean", "--run", str(driver), str(path)],
            input="".join(" ".join(map(str, row))+"\n" for row in rows),
            text=True, stdout=subprocess.PIPE, check=False,
        )
        if result.returncode:
            raise ValueError(result.stdout[:1000])
    failures = 0
    print("pad mask state face prev v hot timer skip old x w next saved "
          "active match altered_speed altered_cache".replace(" ", "\t"))
    for row, line in zip(rows, result.stdout.splitlines(), strict=True):
        print(*row, *line.split(), sep="\t")
        failures += line != ("false false false false" if row[8] else "true true false false")
    print(f"{failures} failed pairs out of {len(rows)}", file=sys.stderr)
    if failures:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
