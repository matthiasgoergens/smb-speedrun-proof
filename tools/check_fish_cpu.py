# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the NTSC slot-5 falling fish update from $CEF0 up to $CF24.

Cross speeds 0..1535 with low Y pixels 0, 1, 8, 15, 16 and 255. For
speeds 227..242 include every low Y pixel. Use both vertical pages
and both extreme subpixels to test carries. Fail on any disagreement
with the byte model or with FishLife.Step for moves staying below
512 pixels. Count page exits separately. This does not check erasure.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from check_loop import reach
from check_transfer_rom import PRG_DIGEST
from replay import read_rom


def trial(cpu, y, v):
    ram = cpu.memory
    cpu.pc, cpu.x, cpu.sp, cpu.p = 0xcef0, 5, 0xfd, cpu.UNUSED
    ram[8] = 5
    ram[0xa5], ram[0x439] = divmod(v, 256)
    ram[0xbb], ram[0xd4], ram[0x41c] = y >> 16, (y >> 8) & 255, y & 255
    reach(cpu, {0xcf24})
    z = ram[0xbb]*65536 + ram[0xd4]*256 + ram[0x41c]
    w = ram[0xa5]*256 + ram[0x439]

    a = v + 13
    clipped = a >= 1280 and a % 256 >= 128
    if clipped:
        a = 1280
    pixel = ((y+v)//256) % 256
    target = ram[0xced5 + (a % 256)//16]
    delta = (pixel-target+128) % 256 - 128
    # $CF14 updates only the fraction, even if adding 16 wraps it.
    expected = a//256*256 + (a + 16*(abs(delta) < 8)) % 256
    if (z, w, cpu.x, cpu.sp) != (y+v, expected, 5, 0xfd):
        raise ValueError(("ROM", y, v, z, w, expected, cpu.x, cpu.sp))

    if z >= 512*256:
        return "exit"
    if v >= 1024:
        if w < 1024:
            raise ValueError(("cap", y, v, z, w))
    else:
        wrap = 1 <= (z//256) % 256 <= 15 and v % 256 >= 227 and w == v+29-256
        if (w < v+13 and not wrap) or w > v+29:
            raise ValueError(("low/high", y, v, z, w))
    if clipped:
        return "clip"
    if w < a:
        return "wrap"
    return "extra" if w > a else "normal"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    counts = Counter()
    for v in range(1536):
        pixels = range(256) if 227 <= v <= 242 else (0, 1, 8, 15, 16, 255)
        for page, pixel, sub in product((0, 1), pixels, (0, 255)):
            y = page*65536 + pixel*256 + sub
            counts[trial(cpu, y, v)] += 1
    if set(counts) != {"normal", "extra", "wrap", "clip", "exit"}:
        raise ValueError(("coverage", counts))
    print("updates", sum(counts.values()), "inside", sum(counts.values())-counts["exit"], counts)


if __name__ == "__main__":
    main()
