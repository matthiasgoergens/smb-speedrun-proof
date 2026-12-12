# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the first four World 8 fish queue dispatches on the NTSC CPU.

Cross columns 221..227, all six-slot occupancy masks, tasks 1, 5 and
7 and both loop flags. Require the first vacancy to take the command
except on task 7. Compare armed columns 224 and 256, and vary the last
live byte independently. Stop on the first unexpected branch or write.
Skip occupied enemy handlers and stop before fish initialisation, so
these tests isolate dispatch with fixed flags between calls.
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


def trial(cpu, col, mask, task, armed, last):
    ram = cpu.memory
    ram[:2048] = [0]*2048
    ram[0x725], ram[0x726] = divmod(col, 16)
    ram[0x75f], ram[0xce], ram[0x1d] = 7, 128, 0
    ram[0x71f], ram[0x745], ram[0x6cd] = task, armed, 20
    live = [(mask >> i) & 1 for i in range(5)] + [last]
    ram[15:21] = live
    ram[22:28], ram[30:36] = [13]*6, [255]*6
    launch = None
    branches = []
    for slot in range(4):
        cpu.pc, cpu.sp, cpu.p = 0xc047, 0xfd, cpu.UNUSED
        cpu.x = ram[8] = slot
        stop = reach(cpu, {0xc882, 0xc06a, 0xc11c, 0xc141, 0xc144})
        branches.append(hex(stop))
        if live[slot]:
            expected = 0xc882
        elif task == 7:
            expected = 0xc06a
        elif col == 256 and armed:
            expected = 0xc11c
        else:
            expected = 0xc141
        if stop != expected or cpu.x != slot:
            raise ValueError(("dispatch", col, mask, task, armed, last, branches, cpu.x))
        if stop == 0xc141:
            launch = slot
            break
        if stop == 0xc11c:
            break

    first = next((i for i in range(4) if not live[i]), None)
    want = None if task == 7 or (armed and col == 256) else first
    types, states = [13]*6, [255]*6
    if want is not None:
        live[want], types[want], states[want] = 1, 20, 0
    actual = (launch, ram[0x6cd], ram[0x745], ram[15:21], ram[22:28], ram[30:36])
    if actual != (want, 20 if want is None else 0, armed, live, types, states):
        raise ValueError(("effects", col, mask, task, armed, last, branches, actual))
    print(col, mask, task, armed, last, launch, ram[0x6cd], *branches)
    return launch


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    print("column mask task armed last launch queue branches")
    counts = Counter()
    for col, mask, task, armed in product(range(221, 228), range(64), (1, 5, 7), (0, 1)):
        counts[task, trial(cpu, col, mask, task, armed, mask >> 5)] += 1
    print("grid", sum(counts.values()), counts)
    # First vacancy at slot 3. A real checkpoint must pre-empt the queue.
    for col, last in product((224, 256), range(256)):
        trial(cpu, col, 7 | (32 if last else 0), 5, 1, last)
    print("paired controls", 256)


if __name__ == "__main__":
    main()
