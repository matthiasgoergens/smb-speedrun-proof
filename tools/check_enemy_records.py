# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check NTSC enemy record decoding and the fallback on isolated ROM paths."""

import argparse
from collections import Counter
import hashlib
from itertools import product
from pathlib import Path

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


TYPE_BASE = 0x9CE0
OFFSET, PAGE_SELECT = 0x0739, 0x073B
POINTER = 0xE9
FLAG, ID = 0x0F, 0x16
VINE_FLAG, FRENZY = 0x0398, 0x06CB
PRIMARY, SECONDARY, WARP = 0x076A, 0x06CC, 0x06D6
DIFFICULTY = 0xC1E5
PARSE, IN_BOUNDS, MASK_ID = 0xC144, 0xC164, 0xC1F1
STORE_ID, GROUP, CANONICAL_SKIP = 0xC208, 0xC22E, 0xC250
FALLBACK, INITIALISE = 0xC216, 0xC226
QUEUE, QUEUE_TABLE, QUEUE_WRITE, QUEUE_READ = 0x06CD, 0x9720, 0x972B, 0xC12F
RETURN = 0x7FFF


def run_counted(cpu, start, ends, *, a=0, x=0, y=0, limit=40):
    cpu.pc, cpu.a, cpu.x, cpu.y = start, a, x, y
    cpu.sp, cpu.p = 0xFD, cpu.UNUSED
    cpu.stPushWord(RETURN - 1)
    for steps in range(limit):
        if cpu.pc in ends:
            return cpu.pc, steps
        cpu.step()
    raise ValueError(f"path from ${start:04x} did not reach {sorted(ends)}")


def run(cpu, start, ends, **kwargs):
    return run_counted(cpu, start, ends, **kwargs)[0]


def verify(label, actual, expected):
    if actual != expected:
        raise ValueError(f"{label}: got {actual!r}, expected {expected!r}")


def enemy_address(memory, area):
    index = memory[TYPE_BASE + area // 32] + area % 32
    if index >= 34:
        raise ValueError(f"invalid enemy table index for area ${area:02x}")
    low = TYPE_BASE + 4 + index
    address = memory[low] + 256 * memory[low + 34]
    if not 0x9D70 <= address < 0xAF00:
        raise ValueError(f"invalid enemy pointer for area ${area:02x}")
    return address


def guard(cpu, offset, first, second):
    memory = cpu.memory
    for slot in (0, 5):
        memory[OFFSET] = offset
        expected = FALLBACK if first == 0xFF else (
            IN_BOUNDS if slot == 0 or first % 16 == 14 or second % 64 == 0x2E
            else RETURN
        )
        verify(f"guard at offset {offset}, slot {slot}",
               run(cpu, PARSE, {IN_BOUNDS, FALLBACK, RETURN}, x=slot), expected)
        verify("guard preserves offset", memory[OFFSET], offset)


def skip(cpu, offset, width):
    memory = cpu.memory
    memory[OFFSET], memory[PAGE_SELECT] = offset, 1
    run(cpu, CANONICAL_SKIP, {RETURN})
    verify("canonical skip", (memory[OFFSET], memory[PAGE_SELECT]), (offset + width, 0))


def other_advances(cpu, offset, first, second, totals):
    """Compare consuming exits with the skip on the same record."""
    memory = cpu.memory
    if first % 16 == 14:
        third = memory[memory[POINTER] + 256 * memory[POINTER + 1] + offset + 2]
        for world in range(8):
            memory[0x075F] = world
            memory[0x0750], memory[0x0751] = 0xFF, 0xFF
            memory[OFFSET], memory[PAGE_SELECT] = offset, 1
            run(cpu, 0xC231, {RETURN}, y=offset)
            verify("transfer advance", (memory[OFFSET], memory[PAGE_SELECT]), (offset + 3, 0))
            dest = (second, third % 32) if third // 32 == world else (0xFF, 0xFF)
            verify("transfer destination", (memory[0x0750], memory[0x0751]), dest)
        totals["transfer"] += 1
        return
    if first % 16 == 15:
        memory[OFFSET], memory[PAGE_SELECT] = offset, 0
        run(cpu, 0xC197, {0xC0CC}, y=offset)
        verify("page advance", (memory[OFFSET], memory[PAGE_SELECT], memory[0x073A]),
               (offset + 2, 1, second % 64))
        totals["page"] += 1
    for flag in (0, 1):
        memory[OFFSET], memory[PAGE_SELECT], memory[FLAG] = offset, 1, flag
        run(cpu, 0xC211, {RETURN})
        verify("post-init advance", (memory[OFFSET], memory[PAGE_SELECT]),
               (offset + 2 * flag, 1 - flag))
    totals["pair"] += 1


def masked_id(cpu, offset, second):
    enemy = second % 64
    end = run(cpu, MASK_ID, {STORE_ID, GROUP}, y=offset + 1)
    verify("ID dispatch", (end, cpu.a), (GROUP if 0x37 <= enemy < 0x3F else STORE_ID, enemy))
    return enemy


def trigger(cpu, area, offset, slot, primary, secondary, entry, *, gated=False):
    """Enter after slot and page checks. Include the real jump table and returns."""
    m = cpu.memory
    m[:2048] = [0] * 2048
    ptr = enemy_address(m, area)
    if gated:
        # RAM copy with the hard-mode-only bit set on the same record.
        m[0x200+offset:0x202+offset] = m[ptr+offset:ptr+offset+2]
        ptr = 0x200
        m[ptr+offset+1] |= 0x40
    m[POINTER:POINTER+2] = [ptr % 256, ptr // 256]
    m[8], m[OFFSET], m[PAGE_SELECT] = slot, offset, 1
    m[PRIMARY], m[SECONDARY], m[WARP] = primary, secondary, 0xA5
    m[ID:ID+6] = [0xFF] * 6
    m[0x1E+slot] = 0xFF
    run(cpu, entry, {RETURN}, x=slot, y=offset + (entry == MASK_ID), limit=64)
    spawn = not (gated and entry == DIFFICULTY and secondary == 0)
    flags, ids = [0] * 6, [0xFF] * 6
    if spawn:
        flags[slot], ids[slot] = 1, 0x34
    case = (area, offset, slot, primary, secondary, entry, gated)
    actual = (cpu.sp, cpu.x, m[OFFSET], m[PAGE_SELECT], m[WARP],
              m[FLAG:FLAG+6], m[ID:ID+6], m[0x1E+slot])
    verify(f"trigger {case}", actual,
           (0xFD, slot, offset+2, 0, 0xA5, flags, ids, 0 if spawn else 0xFF))
    return spawn


def trigger_paths(cpu, candidates):
    # Exercise each byte value of both flags in paired trials. The two
    # difficulty checks are disjoint for a type-$34 record.
    for area, offsets in candidates.items():
        for offset in offsets:
            for slot in range(6):
                for primary in range(256):
                    secondary = 255 - primary
                    for entry in (MASK_ID, DIFFICULTY):
                        trigger(cpu, area, offset, slot, primary, secondary, entry)
                    print(f"trigger area={area:02x} offset={offset} slot={slot} "
                          f"primary={primary} secondary={secondary} both=spawn")
    for secondary in range(256):
        spawned = trigger(cpu, 0x40, 42, 0, 0, secondary, DIFFICULTY, gated=True)
        print(f"gated secondary={secondary} spawn={int(spawned)}")


def ordinary(cpu, area, offset, slot, mask, primary, secondary, stale=False):
    """Predict the full slot vectors at the outer return from a non-trigger pair."""
    m = cpu.memory
    m[:2048] = [0] * 2048
    ptr = enemy_address(m, area)
    second = m[ptr+offset+1]
    enemy = second % 64
    m[POINTER:POINTER+2] = [ptr % 256, ptr // 256]
    m[8], m[OFFSET], m[PAGE_SELECT] = slot, offset, 1
    m[PRIMARY], m[SECONDARY], m[0x074E] = primary, secondary, area // 32
    # Carry on the first group member's X increment.
    m[0x071B], m[0x071D] = 3, 0xF0
    # Distinguish the object pointer, scroll lock, loop flag, warp control
    # and both spawn buffers. No earlier trigger should be erased or copied.
    watched = (0xE7, 0xE8, 0x0723, 0x0745, WARP, FRENZY, QUEUE)
    for i, addr in enumerate(watched):
        m[addr] = 0xA0+i
    watched += (POINTER, POINTER+1)
    before = [m[addr] for addr in watched]
    flags = [(mask >> j) & 1 for j in range(6)]
    ids = [0x34 if stale and not flag else 0xFF for flag in flags]
    if mask:
        ids[flags.index(1)] = 0x34
    m[FLAG:FLAG+6], m[ID:ID+6] = flags, ids
    run(cpu, DIFFICULTY, {RETURN}, x=slot, y=offset, limit=512)
    if second & 0x40 and not secondary:
        targets = []
    elif 0x37 <= enemy < 0x3F:
        count = 2 + ((enemy - 0x37) & 1)
        targets = [j for j in range(5) if not flags[j]][:count]
        enemy = 0 if enemy >= 0x3B else (2 if primary else 6)
    else:
        targets = [slot]
        if enemy == 6 and primary:
            enemy = 2
    for j in targets:
        flags[j], ids[j] = 1, enemy
    case = (area, offset, slot, mask, primary, secondary, stale)
    actual = (cpu.sp, cpu.x, m[OFFSET], m[PAGE_SELECT], [m[addr] for addr in watched],
              m[FLAG:FLAG+6], m[ID:ID+6])
    verify(f"ordinary {case}", actual, (0xFD, slot, offset+2, 0, before, flags, ids))
    return targets


def ordinary_paths(cpu, pairs):
    # The slot and page gates precede entry. Include slot 5 and row F even
    # where ordinary play would never dispatch the pair to this handler.
    totals = Counter()
    for area, offset in pairs:
        for slot, mask, primary, secondary in product(range(6), range(64), range(2), range(2)):
            if mask & (1 << slot):
                continue
            targets = ordinary(cpu, area, offset, slot, mask, primary, secondary)
            dormant = ordinary(cpu, area, offset, slot, mask, primary, secondary, stale=True)
            verify("allocation with stale trigger IDs", dormant, targets)
            totals[len(targets)] += 1
            print(f"ordinary area={area:02x} offset={offset} slot={slot} mask={mask:02x} "
                  f"primary={primary} secondary={secondary} both_targets={targets}")
    print(f"ordinary pairs={len(pairs)} paired_trials={totals.total()} allocations={dict(totals)}")


def fallback(cpu, buffer_id, vine, expected):
    memory = cpu.memory
    memory[FRENZY], memory[VINE_FLAG], memory[ID] = buffer_id, vine, 0xFF
    memory[OFFSET] = 0x5A
    end = run(cpu, FALLBACK, {INITIALISE, RETURN})
    verify("fallback result", (end, memory[ID], memory[OFFSET]),
           (RETURN if expected == 0xFF else INITIALISE, expected, 0x5A))


def queue(cpu):
    """Check both outcomes of the duplicate search for every table index."""
    memory = cpu.memory
    for index in range(256):
        memory[0] = index
        value = memory[QUEUE_TABLE + index]
        if value == 0x34:
            raise ValueError(f"queue source at {index} can supply a trigger")
        for match in (None, 0, 1, 2, 3, 4):
            memory[QUEUE] = 0x34
            memory[ID:ID+5] = [value ^ 1] * 5
            if match is not None:
                memory[ID + match] = value
            run(cpu, QUEUE_WRITE, {RETURN})
            verify("queue write", memory[QUEUE], value if match is None else 0)
        print(f"queue index={index:02x} value={value:02x} duplicate=00")
    for slot in range(6):
        for value in range(256):
            memory[QUEUE], memory[ID+slot], memory[FLAG+slot] = value, 0xFF, 0
            end = run(cpu, QUEUE_READ, {INITIALISE, PARSE}, x=slot)
            expected = (INITIALISE, value, 1) if value else (PARSE, 0xFF, 0)
            verify("queue read", (end, memory[ID+slot], memory[FLAG+slot]), expected)
            verify("queue cleared", memory[QUEUE], 0)
    print("queue read: all 256 bytes in all six slots, including injected type 34")


def controls(cpu):
    memory = cpu.memory
    memory[POINTER], memory[POINTER + 1] = 0, 2
    memory[0x0200:0x0203] = [0x0E, 0xB4, 0]
    skip(cpu, 0, 3)
    masked_id(cpu, 0, 0xB4)
    guard(cpu, 0, 0x0E, 0xB4)
    memory[0x0200:0x0203] = [0x0F, 0xAE, 0]
    skip(cpu, 0, 2)
    guard(cpu, 0, 0x0F, 0xAE)
    fallback(cpu, 0, 0, 0xFF)
    fallback(cpu, 0, 1, 0x2F)
    fallback(cpu, 0x14, 1, 0x14)
    fallback(cpu, 0x34, 0, 0x34)
    for flag in (0, 1):
        memory[FRENZY], memory[FLAG], memory[ID] = 0x34, flag, 0xFF
        run(cpu, FALLBACK, {RETURN})
        verify("type-34 fallback preserves slot activation", (memory[FLAG], memory[ID]),
               (flag, 0x34))
    print("controls: three-byte row E, two-byte row F, slot-5 type 2E, "
          "empty/vine/frenzy fallback, injected type 34")

    # Mutate isolated ROM copies to ensure the checks detect incorrect behaviour.
    for address, replacement, label, check in (
        (0xC258, 0x0F, "skip width", lambda: skip(cpu, 0, 3)),
        (0xC157, 0x06, "slot guard", lambda: guard(cpu, 0, 0x01, 0x34)),
        (0xC1F4, 0xFF, "ID mask", lambda: masked_id(cpu, 0, 0xB4)),
        (0xC223, 0x34, "vine fallback", lambda: fallback(cpu, 0, 1, 0x2F)),
        (0xC213, 0xF0, "post-init cursor", lambda: trigger(cpu, 0x40, 42, 0, 0, 0, MASK_ID)),
        (0xC31A, 0xE9, "enemy pointer", lambda: ordinary(cpu, 0x40, 0, 0, 0, 0, 1)),
        (0xC727, 0x34, "group trigger", lambda: ordinary(cpu, 0x40, 19, 0, 2, 0, 1)),
        (0xC75E, 0x1E, "stale group ID",
         lambda: ordinary(cpu, 0x40, 19, 0, 0, 0, 1, stale=True)),
        (0xC785, 0x61, "group stride", lambda: ordinary(cpu, 0x40, 19, 0, 2, 0, 1)),
    ):
        first = 0x0E if label == "skip width" else 0x01
        second = 0x34 if label == "slot guard" else 0xB4
        memory[0x0200:0x0203] = [first, second, 0]
        check()
        original = memory[address]
        memory[address] = replacement
        try:
            check()
        except ValueError as error:
            print(f"mutation detected ({label}): {error}")
        else:
            raise ValueError(f"mutation was not detected: {label}")
        finally:
            memory[address] = original


def pipe_window(cpu):
    """Compare the 4-2 crossing certificate with isolated 6502 execution."""
    m = cpu.memory
    ptr = enemy_address(m, 0x41)
    verify("4-2 enemy pointer", ptr, 0xA105)
    m[POINTER], m[POINTER+1] = ptr % 256, ptr // 256
    for page, world in ((5, 3), (6, 3), (5, 2)):
        for edge, slot in product(range(1213, 1221), range(6)):
            m[OFFSET], m[0x73A], m[PAGE_SELECT] = 15, page, 0
            m[0x71B], m[0x71D] = divmod(edge+255, 256)
            m[0x75F], m[0x750], m[0x751] = world, 47, 0
            pc = run(cpu, PARSE, (FALLBACK, 0xC24D), x=slot, limit=70)
            destination = tuple(m[0x750:0x752])
            reached = edge >= 1217 and page == 5
            expected = (66, 8) if reached and world == 3 else (47, 0)
            print("pipe", page, world, edge, slot, hex(pc), *destination)
            verify("4-2 pipe", (pc, destination),
                   (0xC24D if reached else FALLBACK, expected))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path, help="local NTSC .nes image or ZIP")
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    cpu = MPU(memory=[0] * 0x8000 + list(prg))
    memory = cpu.memory
    totals = Counter()
    candidates = {}
    pairs = []
    for bank, count in enumerate((3, 22, 3, 6)):
        for room in range(count):
            area = 32 * bank + room
            address = enemy_address(memory, area)
            memory[POINTER], memory[POINTER + 1] = address % 256, address // 256
            offset = 0
            while offset < 254:
                first, second = memory[address + offset:address + offset + 2]
                guard(cpu, offset, first, second)
                if first == 0xFF:
                    print(f"area=${area:02x} offset={offset:02x} terminator")
                    totals["terminators"] += 1
                    break
                width = 3 if first % 16 == 14 else 2
                skip(cpu, offset, width)
                other_advances(cpu, offset, first, second, totals)
                enemy = "--"
                if width == 2:
                    value = masked_id(cpu, offset, second)
                    enemy = f"{value:02x}"
                    if value == 0x34:
                        candidates.setdefault(area, []).append(offset)
                    elif area in (0x40, 0x41):
                        pairs.append((area, offset))
                print(f"area=${area:02x} offset={offset:02x} row={first % 16:x} "
                      f"width={width} potential_id={enemy}")
                totals["records"] += 1
                offset += width
            else:
                raise ValueError(f"unterminated stream for area ${area:02x}")
    verify("type-34 catalogue", candidates, {0x40: [42], 0x41: [40]})
    print(f"alternate advances: {dict(totals)}")
    trigger_paths(cpu, candidates)
    ordinary_paths(cpu, pairs)
    queue(cpu)
    controls(cpu)
    pipe_window(cpu)
    print(f"checked {totals['records']} records and {totals['terminators']} terminators; "
          f"type-34 candidates {candidates}")


if __name__ == "__main__":
    main()
