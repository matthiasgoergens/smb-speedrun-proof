# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check pointer histories in py65, including out-of-range helper calls."""

import argparse
import hashlib
from pathlib import Path

from check_world_store import MPU, PRG_DIGEST, read_rom


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    prg = read_rom(parser.parse_args().rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("Expected World PRG")
    cpu = MPU()
    m = cpu.memory
    m[0x8000:] = prg

    def start(pc, a=0, carry=0):
        m[:2048] = [0xa5]*2048
        cpu.pc, cpu.sp, cpu.p = pc, 255, cpu.UNUSED | carry
        cpu.a, cpu.x, cpu.y = a, 0, 0

    def until(*stops):
        for _ in range(64):
            if cpu.pc in stops:
                return
            cpu.step()
        raise ValueError(f"Unexpected path to {cpu.pc:04X}")

    def pointer():
        return m[6] + 256*m[7]

    print("routine\tinput\tvariant\tindex\taddress")
    for pattern in (0, 255):
        start(0x870e)
        m[0x2007] = pattern
        for index in range(314):
            until(0x871c)
            addr = m[0]+256*m[1]+cpu.y
            print("title", pattern, 0, index, addr, sep="\t")
            assert addr == 0x300+index
            cpu.step()
            assert m[addr] == pattern
        until(0x871c, 0x872d)
        assert cpu.pc == 0x872d

    for a in range(256):
        start(0x9be1, a)
        until(0x9bf5)
        print("direct", a, 0, 0, pointer(), sep="\t")
        assert (m[7] == 5) == (a < 32)
        assert (pointer() < 8192 and pointer() % 2048 >= 0x700) == (a >> 4 in (12, 15))

        for carry in (0, 1):
            start(0xe404, a, carry)
            until(0xe40b)
            print("probe", a, carry, 0, pointer(), sep="\t")
            assert pointer() == 0x500 + 208*carry + (a >> 4)

        start(0xbee2)
        cpu.x = a
        until(0xbef4)
        print("restore", a, 0, 0, pointer()+cpu.y, sep="\t")
        assert m[7] == 5

        for page in (None, 0, 15):
            if page is None:
                start(0x900a, a)
                until(0x9021)
                column = (a & 1)*16
            else:
                start(0x92db)
                m[0x6a0], m[0x726] = a, page
                until(0x92f6)
                column = (a+1) % 32
            assert m[0x6a0] == column
            cpu.pc = 0x94d6
            for row in range(13):
                m[0x6a1+row] = (a+row) % 256
                until(0x94f7)
                addr = pointer()+cpu.y
                print("render", a, page, row, addr, sep="\t")
                assert addr == 0x500 + 208*(column >> 4) + column % 16 + 16*row
                cpu.step()
            until(0x94f7, 0x9503)
            assert cpu.pc == 0x9503


if __name__ == "__main__":
    main()
