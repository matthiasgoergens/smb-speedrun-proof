# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Check the NTSC ROM's player swap, save, continue and world-select routines."""

import argparse
import hashlib
from pathlib import Path

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


SWAP, SAVE = 0x9282, 0x9251
CONTINUE, RESTORE, RESTART = 0x82D8, 0x830E, 0x82C9
WORLD_SELECT, TITLE_TAIL, LOAD_POINTER = 0x826C, 0x82BB, 0x9C03
RETURN = 0x7FFF
WORLD, OTHER_WORLD, AREA, OTHER_AREA = 0x075F, 0x0766, 0x0760, 0x0767
SAVED_WORLD, WORLD_SELECT_FLAG, WORLD_CURSOR = 0x07FD, 0x07FC, 0x076B
TITLE_TIMER, SELECT_TIMER, TWO_PLAYERS, CURRENT_PLAYER = 0x07A2, 0x0780, 0x077A, 0x0753
ONSCREEN, OFFSCREEN = 0x075A, 0x0761


def run(cpu, start, stops, *, a=0, y=0, carry=False):
    cpu.pc, cpu.sp, cpu.a, cpu.y = start, 0xFD, a, y
    cpu.p = cpu.UNUSED | (cpu.CARRY if carry else 0)
    cpu.stPushWord(RETURN - 1)
    for _ in range(100):
        if cpu.pc in stops:
            return cpu.pc
        cpu.step()
    raise ValueError(f"no expected continuation from ${start:04x}, stopped at ${cpu.pc:04x}")


def check(label, actual, expected):
    if actual != expected:
        raise ValueError(f"{label}: got {actual!r}, expected {expected!r}")


def swap(cpu, mode, lives):
    memory = cpu.memory
    onscreen = [3, 7, 2, 1, 5, 6, 13]
    offscreen = [lives, 8, 19, 22, 17, 10, 9]
    memory[ONSCREEN:OFFSCREEN] = onscreen
    memory[OFFSCREEN:OFFSCREEN + 7] = offscreen
    memory[TWO_PLAYERS], memory[CURRENT_PLAYER] = mode, 0x56
    run(cpu, SWAP, {RETURN})
    switched = mode != 0 and lives < 0x80
    active, inactive = (offscreen, onscreen) if switched else (onscreen, offscreen)
    check(f"swap mode={mode} lives={lives}",
          (memory[ONSCREEN:OFFSCREEN], memory[OFFSCREEN:OFFSCREEN + 7],
           memory[CURRENT_PLAYER], bool(cpu.p & cpu.CARRY)),
          (active, inactive, 0x56 ^ switched, not switched))


def save(cpu, world):
    memory = cpu.memory
    memory[WORLD], memory[SAVED_WORLD] = world, world ^ 0xFF
    cleared = (0x0772, 0x07A0, 0x0770)
    for address in cleared:
        memory[address] = 0xA5
    memory[WORLD_SELECT_FLAG] = 0x5A
    run(cpu, SAVE, {RETURN})
    check(f"save world={world}",
          (memory[WORLD], memory[SAVED_WORLD], memory[WORLD_SELECT_FLAG],
           tuple(memory[address] for address in cleared), bool(cpu.p & cpu.CARRY)),
          (world, world, 0x5A, (0, 0, 0), False))


def cursor_state(memory):
    return tuple(memory[address] for address in (WORLD, OTHER_WORLD, AREA, OTHER_AREA))


def continue_game(cpu, saved, mask, timer):
    memory = cpu.memory
    memory[SAVED_WORLD], memory[TITLE_TIMER] = saved, timer
    for address, value in zip((WORLD, OTHER_WORLD, AREA, OTHER_AREA), (2, 4, 6, 8)):
        memory[address] = value
    pc = run(cpu, CONTINUE, {RESTART, LOAD_POINTER}, a=mask, carry=True)
    restored = timer != 0 and mask & 0x80
    expected = (saved, saved, 0, 0) if restored else (2, 4, 6, 8)
    check(f"continue saved={saved} mask={mask} timer={timer}",
          (pc, cursor_state(memory), memory[SAVED_WORLD]),
          (LOAD_POINTER if timer else RESTART, expected, saved))


def restore(cpu, world):
    memory = cpu.memory
    for address in (WORLD, OTHER_WORLD, AREA, OTHER_AREA):
        memory[address] = 0xA5
    run(cpu, RESTORE, {RETURN}, a=world)
    check(f"restore world={world}", cursor_state(memory), (world, world, 0, 0))


def world_select(cpu, flag, cursor, mask, title=1, debounce=0):
    memory = cpu.memory
    memory[WORLD_SELECT_FLAG], memory[WORLD_CURSOR] = flag, cursor
    memory[TITLE_TIMER], memory[SELECT_TIMER] = title, debounce
    for address, value in zip((WORLD, OTHER_WORLD, AREA, OTHER_AREA), (2, 4, 6, 8)):
        memory[address] = value
    pc = run(cpu, WORLD_SELECT, {TITLE_TAIL, RESTART}, a=mask)
    eligible = flag != 0 and mask == 0x40
    selected = eligible and title != 0 and debounce == 0
    new_cursor = (cursor + 1) % 8 if selected else cursor
    expected = (new_cursor, new_cursor, 0, 0) if selected else (2, 4, 6, 8)
    check(f"title flag={flag} cursor={cursor} mask={mask} timer={title}/{debounce}",
          (pc, memory[WORLD_CURSOR], cursor_state(memory),
           memory[TITLE_TIMER], memory[SELECT_TIMER]),
          (RESTART if eligible and not title else TITLE_TAIL, new_cursor, expected,
           24 if eligible and title else title, 16 if selected else debounce))


def minus(cpu):
    memory = cpu.memory
    # Exercise both early outer pipes all the way through area selection.
    for x in (44, 176):
        memory[0x86], memory[0x6D6], memory[0x750] = x, 1, 0xFF
        memory[WORLD] = 0
        run(cpu, 0xDF0C, {0xDF32})
        check("Minus World warp", (memory[WORLD], memory[0x750]), (35, 1))
    # Force the saved world through the loader, not just the title JSR.
    continue_game(cpu, 35, 0x90, 1)
    memory[0x750] = 0xFF
    run(cpu, LOAD_POINTER, {RETURN})
    check("Minus World continue", (memory[WORLD], memory[0x750], memory[0x74E]), (35, 1, 0))


def mutations(cpu):
    for address, replacement, label, check_case in (
        (0x9CB4 + 35, 0, "Minus World offset", lambda: minus(cpu)),
        (0x928B, 0x10, "swap other player lives", lambda: swap(cpu, 1, 0xFF)),
        (0x9255, 0xFC, "continue save address", lambda: save(cpu, 4)),
        (0x82DE, 0xB0, "continue A guard", lambda: continue_game(cpu, 4, 0x80, 1)),
        (0x8312, 0x65, "restore other player", lambda: restore(cpu, 3)),
        (0x826F, 0xD0, "world-select flag", lambda: world_select(cpu, 0, 5, 0x40)),
    ):
        check_case()
        original = cpu.memory[address]
        cpu.memory[address] = replacement
        try:
            check_case()
        except ValueError as error:
            print(f"mutation detected ({label}): {error}")
        else:
            raise ValueError(f"mutation was not detected: {label}")
        finally:
            cpu.memory[address] = original


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path, help="local NTSC .nes image or ZIP")
    args = parser.parse_args()
    prg = read_rom(args.rom)[16:32784]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        parser.error("expected the World NTSC PRG")
    cpu = MPU(memory=[0] * 0x8000 + list(prg))
    for value in range(256):
        swap(cpu, 0, value)
        swap(cpu, 1, value)
        save(cpu, value)
        restore(cpu, value)
        for mask in (0, 0x10, 0x40, 0x80, 0x90, 0xFF):
            for timer in (0, 1):
                continue_game(cpu, value, mask, timer)
        for cursor in range(8):
            for mask in (0, 0x40, 0x41, 0xC0):
                for title, debounce in ((0, 0), (1, 0), (1, 1)):
                    world_select(cpu, value, cursor, mask, title, debounce)
    print("checked 512 player swaps, 256 saves, 256 restores, 3072 continue cases, "
          "and 24576 world-select cases")
    minus(cpu)
    mutations(cpu)


if __name__ == "__main__":
    main()
