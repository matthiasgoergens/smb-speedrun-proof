# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Replay the castle renderer from the object dispatcher on the World PRG."""

import argparse
from collections import Counter
import hashlib
from pathlib import Path

from check_world_store import MPU, PRG_DIGEST, read_rom


def replay(cpu, base, offset, slot, phase):
    m = cpu.memory
    m[:2048] = [0]*2048
    cpu.pc, cpu.sp, cpu.p = 0x9595, 255, cpu.UNUSED
    cpu.x, cpu.y, cpu.a = slot, offset, 0
    m[0xe7], m[0xe8] = base % 256, base >> 8
    m[8] = slot
    m[0x72c] = m[0x72d+slot] = offset
    m[0x730+slot] = phase
    m[0x726] = m[base+offset] >> 4
    m[0x75f], m[0x766] = 2, 3
    writes = []
    for _ in range(4096):
        if cpu.pc == 0x9831:
            return writes, m[0x75f], m[0x766], m[0x770]
        if cpu.pc == 0x981e:
            writes.append(0x6a1+cpu.x)
        cpu.step()
    raise AssertionError((hex(cpu.pc), base, offset, slot, phase))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    prg = read_rom(parser.parse_args().rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("Expected World PRG")
    cpu = MPU()
    m = cpu.memory
    m[0x8000:] = prg
    ordinary, bad = Counter(), []
    print("area\toffset\tstop\trow\tslot\tphase\twrites\tactive\tother\tmode")
    for i in range(34):
        base = m[0x9d2c+i]+256*m[0x9d4e+i]+2
        stop = next(n for n in range(0, 256, 2) if m[base+n] == 0xfd)
        for n in range(0, 256, 2):
            if m[base+n] % 16 != 15 or m[base+n+1] & 0x70 != 0x20:
                continue
            row = m[base+n+1] % 16
            if n < stop:
                ordinary[row] += 1
            if row >= 11:
                bad.append((i, n, stop))
            for slot in range(3):
                for phase in (255, 4, 3, 2, 1, 0):
                    writes, active, other, mode = replay(cpu, base, n, slot, phase)
                    print(i, n, stop, row, slot, phase, len(writes), active, other, mode, sep="\t")
                    expected = list(range(row, 11 if row < 11 else 267))
                    assert writes == [0x6a1 + x % 256 for x in expected]
                    if row < 11:
                        assert (active, other, mode) == (2, 3, 0)
                    else:
                        assert n > stop
                        value = (32, 187, 155, 132, 7)[min(phase, 4)]
                        assert (active, other, mode) == (value, value, value)
    # Vary just the starting nibble in a private copy of the first castle.
    for row in range(16):
        m[0xa46e] = 0x20 + row
        writes, active, other, mode = replay(cpu, 0xa46d, 0, 0, 4)
        print("control", 0, "-", row, 0, 4, len(writes), active, other, mode, sep="\t")
        assert len(writes) == (11-row if row < 11 else 267-row)
        assert (active, other, mode) == ((2, 3, 0) if row < 11 else (7, 7, 7))
    assert ordinary == {0: 12, 6: 24}
    assert bad == [(1, 148, 120), (9, 98, 82)]


if __name__ == "__main__":
    main()
