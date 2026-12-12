# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the World NTSC 8-4 enemy page latch from $C144 through RTS.

Use synthetic screen positions with the loop, queue and frenzy flags clear.
Sweep both streams from cursor zero with ordinary records behind the camera.
Then isolate each transfer at both comparison boundaries, including a
preceding page selector where present. These CPU states need not be playable.
"""

import argparse
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from check_enemy_records import OFFSET, PAGE_SELECT, PARSE, POINTER, RETURN, enemy_address, verify
from prove_accel import PRG_DIGEST
from replay import read_rom


LAND, WATER = 101, 2
PAGE = 0x73A
# Cursor, pixel X, unmasked area byte and destination page.
TRANSFERS = {
    LAND: ((2, 896, 101, 1), (9, 1328, 229, 7), (18, 2128, 101, 1),
           (29, 2544, 101, 12), (34, 3392, 101, 1), (39, 3648, 2, 0),
           (44, 4336, 229, 1)),
    WATER: ((16, 1056, 101, 16),),
}
ORDINARY = {
    LAND: (944, 1120, 2048, 2080, 2224, 2256, 2480, 2512, 4368, 4464, 4688, 4720, 5008),
    WATER: (320, 448, 496, 640, 816, 848, 896, 1024),
}


def setup(cpu, area, cursor=0, page=0, latch=0):
    m = cpu.memory
    m[:2048] = [0]*2048
    m[POINTER:POINTER+2] = enemy_address(m, area).to_bytes(2, "little")
    m[OFFSET:PAGE_SELECT+1] = [cursor, page, latch]
    m[0x75F] = 7
    m[0x750:0x752] = [255, 255]


def invoke(cpu, slot, edge):
    """Preserve RAM across calls and observe the actual comparison and exit."""
    m = cpu.memory
    m[8] = cpu.x = slot
    m[0x71B], m[0x71D] = divmod(edge+255, 256)
    cpu.pc, cpu.sp, cpu.p = PARSE, 0xFD, cpu.UNUSED
    cpu.stPushWord(RETURN-1)
    comparison = None
    path = None
    for _ in range(192):
        if cpu.pc == RETURN:
            verify("RTS", (cpu.sp, cpu.x), (0xFD, slot))
            return path, comparison
        if cpu.pc == 0xC1B6:
            pos = m[0x6E+slot]*256 + m[0x87+slot]
            comparison = (m[OFFSET], pos, m[PAGE_SELECT])
        if cpu.pc in (0xC163, 0xC216, 0xC231, 0xC250):
            path = cpu.pc
        cpu.step()
    raise ValueError(("missing return", slot, edge, hex(cpu.pc)))


def sweep(cpu, area):
    setup(cpu, area)
    m = cpu.memory
    transfers, ordinary = [], []
    for _ in range(64):
        path, comparison = invoke(cpu, 0, 5000)
        if path == 0xC216:
            verify("terminator", (comparison, m[OFFSET]), (None, 57 if area == LAND else 19))
            break
        cursor, x, _ = comparison
        if path == 0xC231:
            transfers.append((cursor, x, m[0x750], m[0x751]))
            stride = 3
        else:
            verify("ordinary skip", path, 0xC250)
            ordinary.append(x)
            stride = 2
        verify(("consume", area, cursor), (m[OFFSET], m[PAGE_SELECT]), (cursor+stride, 0))
    else:
        raise ValueError(("unterminated sweep", area))
    verify(("transfers", area), tuple(transfers), TRANSFERS[area])
    verify(("ordinary", area), tuple(ordinary), ORDINARY[area])
    print("area", area, "transfers", transfers, "ordinary", ordinary)


def transfer(cpu, record, slot, distance, latch):
    cursor, x, dest, page = record
    edge = x-distance
    hit = distance <= 303
    label = (cursor, x, slot, edge, latch)
    m = cpu.memory
    observed = invoke(cpu, slot, edge)
    verify(label, observed, (0xC231 if hit else 0xC216, (cursor, x, latch)))
    verify(label, m[OFFSET:PAGE_SELECT+1],
           [cursor + 3*hit, x//256, 0 if hit else latch])
    verify(label, m[0x750:0x752], [dest, page] if hit else [255, 255])


def boundaries(cpu, area, record):
    cursor, x, dest, _ = record
    distances = (304, 303, 302, 255, 254)
    for slot, distance, latch in product(range(6), distances, (0, 1)):
        # When the page advance has already happened, a retry must not repeat it.
        advance = int(dest >= 128 and not latch)
        setup(cpu, area, cursor, x//256-advance, latch)
        transfer(cpu, record, slot, distance, latch+advance)
    print("area", area, "cursor", cursor, "first camera", x-303, "both latch forms")

    # Page at the start of the preceding selector in the full stream.
    previous = {2: 0, 34: 9, 39: 13, 44: 14}
    if area != LAND or cursor not in previous:
        return
    for slot, distance in product(range(6), distances):
        setup(cpu, area, cursor-2, previous[cursor])
        if slot == 5:
            verify("selector blocked", invoke(cpu, slot, x-distance), (0xC163, None))
            verify("unchanged selector", cpu.memory[OFFSET:PAGE_SELECT+1],
                   [cursor-2, previous[cursor], 0])
            continue
        transfer(cpu, record, slot, distance, 1)
        if distance == 304:
            # Slot 5 can now process row 14 even though it cannot read row 15.
            transfer(cpu, record, 5, 303, 1)
    print("selector", cursor-2, "slots 0–4 read, slot 5 blocked then admitted on retry")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected World NTSC")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    for area, records in TRANSFERS.items():
        sweep(cpu, area)
        for record in records:
            boundaries(cpu, area, record)

    # Clear the latch at cursor 44 while retaining page 16.
    # Only this artificial case should advance the record to page 17.
    for slot in range(6):
        setup(cpu, LAND, 44, 16, 0)
        for edge in (4033, 4288, 4289):
            transfer(cpu, (44, 4592, 229, 1), slot, 4592-edge, 1)
    print("cursor 44 with latch cleared on page 16 stalls at 4033 and passes at 4289")


if __name__ == "__main__":
    main()
