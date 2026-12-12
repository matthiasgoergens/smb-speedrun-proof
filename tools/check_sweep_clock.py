# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Test dispatch order after a synthetic World 8 fish queue issue.

Issue from column 221 on parser tasks 4 and 8. Cross all timer bytes
with an optional paused update. Separately cross all occupancy masks
with inactive, ordinary and points-awarding score displays. Fail on
any skipped slot, unexpected consume or advance. Screen construction
and victory are controls where the normal ordering does not apply.
These CPU calls omit most of the NMI prologue, PPU waits and input sampling.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


WATCH = {0x815c, 0x8175, 0x8178, 0x838b, 0x8397, 0x8567, 0x86e9,
         0x92b0, 0x92bf, 0x92db, 0x93fc, 0x973c, 0xaeea, 0xaf01,
         0xaf6f, 0xaf92, 0xc047, 0xc141}


def fixture(prg, task, mask=0, score=0):
    cpu = MPU()
    m = cpu.memory
    m[0x8000:] = prg
    m[0x770], m[0x772], m[0x73c] = 1, 3, 8
    m[0x71f] = task
    m[0x725] = m[0x72a] = 13
    m[0x726] = 13
    m[0xe7], m[0xe8] = 0xfc, 0xa3
    m[0x72c], m[0x74e] = 74, 3
    m[0x730:0x733] = [255]*3
    m[0x75f] = 7
    m[0x71a], m[0x71b], m[0x6d], m[0x86] = 12, 13, 12, 128
    m[0xb5], m[0xce], m[14] = 1, 128, 8
    # Empty enemy stream isolates the queued command.
    m[0xe9], m[0xea], m[0x600] = 0, 6, 255
    for i in range(6):
        m[15+i], m[22+i] = (mask >> i) & 1, 13
        m[0x6e+i], m[0x87+i] = 12, 20+i*14
        m[0xb6+i], m[0xcf+i] = 1, 176
        m[0x110+i], m[0x12c+i] = int(bool(score)), score
    return cpu


def state(cpu):
    m = cpu.memory
    return m[0x71f], 16*m[0x725]+m[0x726], m[0x6cd]


def run(cpu, pc, stop=0x8000):
    cpu.pc, cpu.sp, cpu.p = pc, 0xfd, cpu.UNUSED
    cpu.stPushWord(0x7fff)
    log = []
    for _ in range(40000):
        if cpu.pc in WATCH:
            log.append((cpu.pc, cpu.x, state(cpu)))
        if cpu.pc == stop:
            return log
        cpu.step()
    raise ValueError(("instruction limit", hex(cpu.pc), log[-10:]))


def normal(prg, task, timer, pause, mask, score):
    cpu = fixture(prg, task, mask, score)
    m = cpu.memory
    issue = run(cpu, 0xaf6f)
    if ([pc for pc, _, _ in issue] != [0xaf6f, 0x92b0, 0x93fc, 0x973c, 0x92bf, 0xaf92]
            or state(cpu) != (task-1, 221, 20)):
        raise ValueError(("issue", issue))
    m[0x747] = timer
    if pause:
        m[0x776] = 1
        held = run(cpu, 0x80f0, 0x8178)
        if [pc for pc, _, _ in held] != [0x815c, 0x8178] or state(cpu) != (task-1, 221, 20):
            raise ValueError(("pause", held))
        m[0x776] = 0
    # Task 7 blocks even a vacancy. Test its successor on empty
    # fixtures without assuming that occupied enemies persist.
    tasks = (7, 6) if task == 8 and mask == 0 else (task-1,)
    for current in tasks:
        # The preceding draw may have requested VRAM buffer 6.
        # Execute the NMI's STA $0773 with A=0 from $80D3.
        cpu.pc, cpu.a = 0x80db, 0
        cpu.step()
        log = run(cpu, 0x80f0, 0x8178)
        pcs = [pc for pc, _, _ in log if pc != 0xc141]
        expected = [0x815c, 0x8175, 0xaeea, 0xaf01] + [0xc047]*6 + [0xaf6f]
        expected.extend([0x92b0, 0x92bf, 0xaf92, 0x8178])
        slots = [x for pc, x, _ in log if pc == 0xc047]
        if (pcs != expected or slots != list(range(6)) or
                any(s[:2] != (current, 221) for pc, _, s in log if pc == 0xc047)):
            raise ValueError(("order", log))
        launch = [x for pc, x, _ in log if pc == 0xc141]
        first = next((i for i in range(6) if not mask >> i & 1), None)
        want = [] if current == 7 or first is None else [first]
        if launch != want or state(cpu) != (current-1, 221, 0 if want else 20):
            raise ValueError(("service", log, state(cpu)))
    print(task, timer, pause, mask, score, current, launch, *state(cpu))


def setup(prg, page, dry):
    cpu = fixture(prg, 0)
    m = cpu.memory
    m[0x725], m[0x726] = page, 0
    m[0x72a], m[0x72c] = 0, 0
    m[0x728] = page if dry else 0
    if not dry:
        m[0xe7], m[0xe8] = 0x6a, 0xa4  # ROM terminator outside the tile buffer
    m[0x73c] = 8
    run(cpu, 0x902a, 0x902f)
    if m[0x71e] != 11:
        raise ValueError("batch count")
    for batch in range(12):
        m[0x773] = 0
        log = run(cpu, 0x86e6)
        calls = [s for pc, _, s in log if pc == 0x92b0]
        want = [(t, 16*page+2*batch+(i >= 4), 0)
                for i, t in enumerate((0, 7, 6, 5, 4, 3, 2, 1))]
        if (calls != want or state(cpu) != (0, 16*page+2*batch+2, 0)
                or m[0x71e] != (10-batch) % 256 or m[0x73c] != 8+(batch == 11)):
            raise ValueError(("screen batch", page, batch, calls, state(cpu)))
        print("setup", dry, page, batch, *state(cpu), m[0x71e], m[0x73c])


def controls(prg):
    cpu = fixture(prg, 4)
    cpu.memory[0x772] = 1
    build = run(cpu, 0x8212)
    pcs = [pc for pc, _, _ in build]
    if (pcs.count(0x86e9) != 4 or 0xc047 in pcs or pcs.index(0x973c) >= pcs.index(0x92db)
            or state(cpu) != (0, 222, 20)):
        raise ValueError(("screen", build))
    cpu = fixture(prg, 1)
    m = cpu.memory
    m[0x770] = m[0x772] = 2
    m[0x34], m[0x6cd] = 13, 20
    victory = run(cpu, 0x8212)
    pcs = [pc for pc, _, _ in victory]
    if (0xaf01 in pcs or pcs.index(0x92db) >= pcs.index(0x8397)
            or [x for pc, x, _ in victory if pc == 0xc047] != [0]
            or state(cpu) != (0, 222, 0)):
        raise ValueError(("victory", victory))
    for name, log in (("screen", build), ("victory", victory)):
        print(name, [(hex(pc), x, s) for pc, x, s in log])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC")
    print("issue timer pause mask score lastSweep launch task column queue")
    for task, timer, pause in product((4, 8), range(256), (0, 1)):
        normal(prg, task, timer, pause, 0, 0)
    for task, mask, score in product((4, 8), range(64), (0, 1, 43)):
        normal(prg, task, 0, 0, mask, score)
    for page in range(13):
        setup(prg, page, False)
    for page in (0, 12):
        setup(prg, page, True)
    controls(prg)


if __name__ == "__main__":
    main()
