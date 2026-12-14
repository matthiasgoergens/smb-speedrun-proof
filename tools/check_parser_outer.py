# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the World object parser through the first dispatch or slot return."""

import argparse
from collections import Counter
import hashlib
from pathlib import Path

from check_world_store import MPU, PRG_DIGEST, read_rom


# First byte, second byte, parser page, screen page, latch, backloading.
# Exercise both skip calls, both page-flag outcomes, and rejected calls.
SCENARIOS = [
    (0xfd, 0x26, 0, 0, 0, 0),
    (0x0f, 0x26, 0, 0, 0, 0),
    (0x0f, 0x26, 0, 1, 0, 0),
    (0x0f, 0x26, 1, 0, 0, 0),
    (0x0f, 0xa6, 0, 1, 0, 0),
    (0x0f, 0xa6, 0, 1, 1, 0),
    (0x0d, 0x04, 0, 0, 0, 0),
    (0x0d, 0x04, 0, 0, 1, 0),
    (0x0d, 0x44, 0, 0, 0, 0),
    (0x0e, 0x00, 0, 1, 0, 1),
    (0x0e, 0x00, 0, 0, 0, 1),
    (0x0f, 0xa6, 255, 0, 0, 0),
]


def check(cpu, cursor, slot, status, scenario):
    m = cpu.memory
    first, second, page, screen, latch, loading = scenario
    saved = cursor ^ 128
    m[0x400+cursor], m[0x400+(cursor+1) % 256] = first, second
    m[0x400+saved], m[0x400+(saved+1) % 256] = 0x0f, 0x26
    m[0xe7], m[0xe8] = 0, 4
    m[0x725], m[0x726], m[0x728] = screen, 0, loading
    m[0x72a], m[0x72b], m[0x72c] = page, latch, cursor
    m[0x72d+slot], m[0x730+slot] = saved, status
    cpu.pc, cpu.x, cpu.y = 0x950a, slot, cursor ^ 64
    cpu.sp, cpu.p, cpu.a = 255, cpu.UNUSED, 0
    old = None
    route = None
    fresh = status >= 128
    for _ in range(128):
        pc = cpu.pc
        if pc == 0x9511:
            old = bytes(m[:2048])
        if pc in (0x9565, 0x956e):
            assert old is not None
            assert old[:0x729] == bytes(m[:0x729])
            assert old[0x72c:] == bytes(m[0x72c:2048])
            assert cpu.x == slot
            if pc == 0x9565:
                assert cpu.y == cursor
                route = "object"
            else:
                assert first != 0xfd and fresh
                assert cpu.y in (cursor, (cursor+1) % 256)
                route = "skip-current" if cpu.y == cursor else "skip-next"
        if pc == 0x959f:
            assert cpu.y == (cursor if fresh else saved)
        if pc == 0x965c:
            assert fresh and first != 0xfd and route == "object"
            assert m[0x72d+slot] == cursor
            route = "save"
        if pc in (0x9664, 0x9571):
            assert route is not None
            after = m[0x72c]
            advanced = route != "object"
            assert after == (cursor+2*advanced) % 256
            assert m[0x72d+slot] == (cursor if route == "save" else saved)
            if first == 0xfd:
                assert not advanced
                assert pc == (0x9571 if fresh else 0x9664)
            if not fresh:
                assert pc == 0x9664 and cpu.a == 18 and not advanced
            if fresh and pc == 0x9664:
                assert route == "save"
            return route, pc, after, m[0x72d+slot]
        cpu.step()
    raise AssertionError((hex(cpu.pc), cursor, slot, status, scenario))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    prg = read_rom(parser.parse_args().rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("Expected World PRG")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    counts = Counter()
    print("cursor\tslot\tstatus\tcase\troute\tstop\tcurrent\tsaved")
    for cursor in range(256):
        for slot in range(3):
            for status in (0, 127, 128, 255):
                for i, scenario in enumerate(SCENARIOS):
                    result = check(cpu, cursor, slot, status, scenario)
                    counts[result[0]] += 1
                    print(cursor, slot, status, i, *result, sep="\t")
    assert set(counts) == {"object", "skip-current", "skip-next", "save"}


if __name__ == "__main__":
    main()
