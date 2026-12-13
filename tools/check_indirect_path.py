# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Cross-check the World indirect store certificate by forward reachability."""

import argparse
import hashlib
from pathlib import Path

from check_world_store import Disassembler, MPU, PRG_DIGEST, read_rom


def lengths():
    cpu = MPU()
    decoder = Disassembler(cpu)
    result = []
    for op in range(256):
        cpu.memory[0] = op
        length, instruction = decoder.instruction_at(0)
        result.append(0 if instruction == "???" else length)
    path = Path(__file__).resolve().parents[1] / "Speedrun/IndirectPath.lean"
    table = path.read_text().split("Array Nat := #[")[1].split("]")[0]
    assert result == list(map(int, table.split(",")))
    return result


def scan(m, width):
    def word(i):
        return m[i] + 256*m[(i+1) % 65536]

    def branch(i):
        return (i + 2 + (m[i+1]+128) % 256 - 128) % 65536

    roots = {word(i) for i in (0xfffa, 0xfffc, 0xfffe)}
    for i in range(0x8000, 0xfffe):
        op = m[i]
        if op in (0x20, 0x4c):
            target = word(i+1)
            roots.add(target)
            if op == 0x20 and target == 0x8e04:
                for y in range(1, 256, 2):
                    roots.add(m[i+2+y] + 256*m[i+2+(y+1) % 256])
        elif op == 0x6c:
            target = word(i+1)
            if target >= 0x8000:
                roots.add(m[target] + 256*m[target & 0xff00 | (target+1) & 255])
        elif op % 32 == 16:
            roots.add(branch(i))

    stops = {0, 0x40, 0x60, 0x4c, 0x6c}
    reached = set()
    for i in roots:
        while 0x8000 <= i < 65536 and i not in reached:
            reached.add(i)
            op = m[i]
            if not width[op] or op in stops:
                break
            i += width[op]

    def continues(pc, depth):
        if depth == 0 or not 0x8000 <= pc < 0xfffe:
            return True
        op = m[pc]
        if op == 0x20:
            return word(pc+1) >= 0x8000
        if not width[op]:
            return False
        return (op in stops or continues(pc+width[op], depth-1)
                or (op % 32 == 16 and continues(branch(pc), depth-1)))

    return {pc: (pc in reached, continues(pc, 16))
            for pc in range(0x8000, 65536) if m[pc] in (0x81, 0x91)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    prg = read_rom(parser.parse_args().rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError("Expected World PRG")
    m = bytearray(32768) + prg
    width = lengths()
    rows = scan(m, width)
    print("pc\tentry\tcontinuation")
    for pc, (entry, later) in rows.items():
        print(f"{pc:04X}\t{entry}\t{later}")
    assert len(rows) == 130
    assert {pc for pc, pair in rows.items() if all(pair)} == {
        0x871c, 0x90dc, 0x94f7, 0xb9b5, 0xbd4b, 0xbe35, 0xbef4, 0xde20, 0xe007}
    for pc, edit, value in [(0x938d, 0xfffa, b"\x8d\x93"),
                            (0xa513, 0xa515, b"\x60"),
                            (0xa6bf, 0xa6c3, b"\x80")]:
        changed = m.copy()
        changed[edit:edit+len(value)] = value
        assert not all(rows[pc]) and all(scan(changed, width)[pc]), hex(pc)


if __name__ == "__main__":
    main()
