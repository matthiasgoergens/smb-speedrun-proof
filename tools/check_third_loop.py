# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Exercise the three rewind opportunities in the World NTSC castle.

At column 256 run four slot sweeps, changing the occupancy mask on
one selected task. Pair an isolated edit with one that persists
through later sweeps. All slots start live before the edit.
Use the real gate, task dispatch, increment and decrement. Omit the
non-column task bodies. Check every mask with and without a queued
end command. These are synthetic states with no reachability claim.
"""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from check_loop import reach
from prove_accel import PRG_DIGEST
from replay import read_rom


def sweep(cpu):
    cpu.pc, cpu.sp = 0xaf01, 0xfd
    seen = []
    for _ in range(20000):
        if cpu.pc == 0xc047:
            seen.append(cpu.x)
        if cpu.pc in (0xc08c, 0xaf10):
            if seen != list(range(len(seen))):
                raise ValueError(("dispatch order", seen))
            if cpu.pc == 0xc08c:
                return seen[-1]
            if len(seen) != 6:
                raise ValueError(("incomplete sweep", seen))
            return None
        cpu.step()
    raise ValueError(("timeout", hex(cpu.pc)))


def gate(cpu):
    ram = cpu.memory
    cpu.pc, cpu.sp = 0xaf6f, 0xfd
    reach(cpu, {0xaf8f})
    cpu.step()
    if cpu.pc != 0x92b0:
        raise ValueError(("gate", hex(cpu.pc)))
    entry = reach(cpu, {0x92db, 0x88ae, 0x93fc})
    if entry == 0x92db:
        reach(cpu, {0x92f6})
    cpu.pc = 0x92bf
    reach(cpu, {0x92c4, 0x92c7})
    return ram[0x71f], 16*ram[0x725]+ram[0x726]


def trial(prg, task, mask, queue, persistent):
    cpu = MPU()
    ram = cpu.memory
    ram[0x8000:] = prg
    ram[0x75f], ram[0x725], ram[0x745] = 7, 16, 12
    ram[0xce], ram[0x73d], ram[0x6cd] = 128, 32, queue
    for current in (0, 7, 6, 5):
        if current == 0 or current == task or not persistent:
            occupancy = mask if current == task else 63
            ram[15:21] = [(occupancy >> i) & 1 for i in range(6)]
            ram[22:28] = [13]*6
        occupied = sum(1 << i for i in range(6) if ram[15+i])
        if occupied != occupancy:
            raise ValueError(("changed", task, mask, queue, current, occupied))
        slot = sweep(cpu)
        first = next((i for i in range(6) if not occupancy & (1 << i)), None)
        expected = None if current == 7 else first
        if slot != expected or ram[0x6cd] != queue or ram[0x71f] != current:
            raise ValueError(("sweep", task, mask, queue, current, slot, expected))
        if slot is not None:
            return current, slot
        actual = gate(cpu)
        if actual != ((current-1) % 8, 256 + (current == 5)):
            raise ValueError(("parser", task, mask, queue, current, actual))
    return "cross", 257


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("unexpected NTSC PRG")
    counts = Counter()
    for case in product((0, 7, 6, 5), range(64), (0, 24), (False, True)):
        outcome = trial(prg, *case)
        print(*case, *outcome)
        counts[case[-1], outcome[0]] += 1
    print(counts)


if __name__ == "__main__":
    main()
