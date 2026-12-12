# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the loop command and rewind paths in the World NTSC PRG."""

import argparse
from collections import Counter
import hashlib
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from check_transfer_rom import PRG_DIGEST
from replay import read_rom


def reach(cpu, stops):
    for _ in range(128):
        if cpu.pc in stops:
            return cpu.pc
        cpu.step()
    raise ValueError(("unexpected control flow", hex(cpu.pc)))


def trial(cpu, base, y, world, flag):
    ram = cpu.memory
    ram[:0x800] = [0xa5]*0x800
    ram[0xe7], ram[0xe8] = base % 256, base // 256
    ram[0x745] = flag
    ram[0x739] = 44
    # Match the first World 4 loop page, but fail the height test.
    ram[0x75f], ram[0x725], ram[0x726], ram[0xce] = world-1, 5, 0, 0
    cpu.pc, cpu.sp, cpu.y, cpu.p = 0x95d2, 0xfd, y, cpu.UNUSED
    reach(cpu, {0x95dd})
    marked = ram[0x745]
    cpu.pc = 0xc0cc
    # Stop immediately after the return from ExecGameLoopback, before
    # KillAllEnemies. A skipped loop instead reaches ChkEnemyFrenzy.
    stop = reach(cpu, {0xc11f, 0xc12f})
    print(hex(base), y, world, flag, marked, hex(stop), ram[0x739])
    return marked, stop, ram[0x739]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("expected World NTSC")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    print("base Y world initialFlag finalFlag stopPC offset")
    results = Counter()
    for base in (0xac37, 0xacda, 0xa9d0, 0xa212):
        for y in range(256):
            result = trial(cpu, base, y, 4, 0)
            rewind = base == 0xa212 and y in (51, 95)
            expected = (1, 0xc11f, 0) if rewind else (0, 0xc12f, 44)
            if result != expected:
                raise ValueError(("loop", hex(base), y, result, expected))
            results[hex(base), rewind] += 1
    # Deliberately dirty flag. The World 1 search must exhaust the
    # table, whereas World 4 can rewind even with a clean object byte.
    for flag in range(1, 256):
        for world in (1, 4):
            expected = (flag, 0xc12f, 44) if world == 1 else (flag, 0xc11f, 0)
            result = trial(cpu, 0xac37, 0, world, flag)
            if result != expected:
                raise ValueError(("dirty flag", world, flag, result))
            results["dirty", world] += 1
    print(results, file=sys.stderr)


if __name__ == "__main__":
    main()
