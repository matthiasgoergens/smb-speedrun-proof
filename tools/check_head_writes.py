# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Trace NTSC head-block and coin writes with NES internal RAM mirroring."""

import argparse
from collections import Counter, defaultdict
from dataclasses import dataclass, replace
import hashlib
from itertools import product
import json
from pathlib import Path
import sys

from py65.devices.mpu6502 import MPU

from prove_accel import PRG_DIGEST
from replay import read_rom


HEAD, COIN = 0xBCED, 0xDE05
PROTECTED = (0x57, 0x6D, 0x86, 0x0400, 0x0700, 0x0705)
TILES = (0xC1, 0xC0, 0x5F, 0x60, *range(0x55, 0x5F))
DISPATCH = (0xBDD2, 0xBB38, 0xBB38, 0xBDD8, 0xBDD2, 0xBDDF, 0xBDD5, 0xBB38, 0xBDD8)
PROBES = ((0x0500, 0), (0x050F, 0x10), (0x05D0, 0x30), (0x05DF, 0xC0))


class Memory:
    def __init__(self, prg):
        self.data = [0] * 0x8000 + list(prg)
        self.pc = None
        self.index = None
        self.writes = []

    @staticmethod
    def physical(address):
        return address & 0x07FF if address < 0x2000 else address

    def __getitem__(self, address):
        return self.data[self.physical(address)]

    def __setitem__(self, address, value):
        physical = self.physical(address)
        if self.pc is not None:
            self.writes.append((self.pc, address, physical, value, self.index))
        if physical < 0x8000:
            self.data[physical] = value

    def reset(self):
        self.pc = None
        self.writes.clear()
        self.data[:0x8000] = [0] * 0x8000


@dataclass(frozen=True)
class Fixture:
    entry: int = HEAD
    tile: int = 0x54
    small: int = 1
    slot: int = 0
    pointer: int = 0x0504
    row: int = 0x10
    player: int = 0
    offset: int = 0
    vine: int = 0
    coin_above: bool = False
    coin_tally: int = 99
    area: int = 1
    page: int = 3


def load(ram, case):
    ram.reset()
    values = {
        0x57: 0x0D, 0x6D: case.page, 0x86: 0xFA, 0x0400: 0x21, 0x0700: 0x0D,
        0x0705: 0x40, 0xCE: 0x90, 0xB5: 1, 0x0770: 1, 0x0772: 3,
        0x0754: case.small, 0x0756: int(not case.small),
        0x0753: case.player, 0x075E: case.coin_tally, 0x075A: 2, 0x074E: case.area,
        0x03EE: case.slot, 0x0300: case.offset, 0x0398: case.vine,
        0x02: case.row, 0x06: case.pointer % 256, 0x07: case.pointer // 256,
    }
    for address, value in values.items():
        ram[address] = value
    ram[case.pointer + case.row] = case.tile
    if case.coin_above:
        ram[case.pointer + case.row - 16] = 0xC2


def execute(cpu, case, matcher=None):
    ram = cpu.memory
    load(ram, case)
    before = tuple(ram[address] for address in PROTECTED)
    cpu.pc, cpu.sp, cpu.p = case.entry, 0xFD, cpu.UNUSED
    cpu.a, cpu.x, cpu.y = case.tile, 0x33, 0x44
    cpu.stPushWord(0x7FFF)
    targets = []
    for _ in range(4000):
        pc = cpu.pc
        if pc == 0xBDB1 and matcher is not None:
            last = next(w for w in reversed(ram.writes) if w[2] == 5)
            matcher.append((cpu.a, ram[5], last[0], last[3]))
        _, mode = cpu.disassemble[ram[pc]]
        ram.pc = pc
        ram.index = (
            ("X", cpu.x) if mode in ("zpx", "abx", "inx") else
            ("Y", cpu.y) if mode in ("zpy", "aby", "iny") else None
        )
        cpu.step()
        if pc == 0x8E16:
            targets.append(cpu.pc)
        if cpu.pc == 0x8000 and cpu.sp == 0xFD:
            ram.pc = None
            after = tuple(ram[address] for address in PROTECTED)
            return before, after, ram.writes, targets
    raise ValueError(f"routine did not return for {case}, pc=0x{cpu.pc:04x}")


def bounded_cases():
    for tile, small, slot, (pointer, row), player, offset, vine, coin in product(
        (*TILES, 0x51, 0x52, 0x54, 0xFF), (0, 1), (0, 1), PROBES, (0, 1),
        (0, 0x15), (0, 2), (False, True),
    ):
        if row == 0 and coin:
            continue
        yield Fixture(HEAD, tile, small, slot, pointer, row, player, offset, vine, coin)
    for (pointer, row), player, offset, tally, area in product(
        PROBES, (0, 1), (0, 0x15), (0, 99), range(4)
    ):
        yield Fixture(entry=COIN, tile=0xC2, pointer=pointer, row=row,
                      player=player, offset=offset, coin_tally=tally, area=area)


def expected_dispatch(case):
    # Erasing a coin above the block reuses scratch byte $05 for a
    # nametable address before BumpBlock looks up the original metatile.
    if case.entry != HEAD or case.tile not in TILES or case.coin_above:
        return []
    slot = TILES.index(case.tile)
    return [DISPATCH[slot if slot < 9 else slot - 5]]


def aliases():
    coin = Fixture(entry=COIN, tile=0xC2)
    return (
        ("zero-page block slot", Fixture(slot=0x31), 0x57, 0xBCFA),
        ("absolute block slot", Fixture(slot=0x1C), 0x0400, 0xBD04),
        ("block buffer mirrors speed", Fixture(pointer=0x0847), 0x57, 0xBD4B),
        ("head VRAM offset", Fixture(offset=0xF5), 0x0400, None),
        ("vine index", Fixture(tile=0x56, vine=0x66), 0x0400, None),
        ("coin buffer targets X", replace(coin, pointer=0x0076), 0x86, 0xDE20),
        ("coin status-bar VRAM offset", replace(coin, offset=0xF4), 0x0400, None),
        ("coin player index mirrors speed", replace(coin, player=40), 0x57, None),
        ("coin player index mirrors page", replace(coin, player=75, page=0x0D), 0x6D, None),
        ("coin player index mirrors X", replace(coin, player=119), 0x86, None),
    )


def probe(cpu, a, carry):
    cpu.memory.reset()
    cpu.pc, cpu.sp, cpu.a, cpu.p = 0xE404, 0xFD, a, carry
    cpu.stPush(0xAB)
    for _ in range(24):
        cpu.step()
        if cpu.pc == 0xE40B:
            if cpu.sp != 0xFC or cpu.stPop() != 0xAB:
                raise ValueError("block probe corrupted the pending stack byte")
            return cpu.memory[6] + 256 * cpu.memory[7]
    raise ValueError("block probe failed to return")


def check_probe(prg):
    cpu = MPU(memory=Memory(prg))
    for a, carry in product(range(256), range(2)):
        actual = probe(cpu, a, carry)
        expected = (0x05D0 if carry else 0x0500) + a // 16
        if actual != expected:
            raise ValueError((a, carry, actual, expected))
    cpu.memory.data[0x9BE0] = 0x08
    if probe(cpu, 0, 1) != 0x08D0:
        raise ValueError("high-byte table mutation missed")
    print("512 probe pointers matched, high-byte mutation detected")


def check_coin_above(cpu):
    for tile in TILES:
        base = Fixture(tile=tile, pointer=0x05D7, row=0x70, offset=7, slot=1)
        for coin in (False, True):
            case = replace(base, coin_above=coin)
            matcher = []
            _, _, _, targets = execute(cpu, case, matcher)
            expected_pc = 0x8AC9 if coin else 0xBD53
            value = matcher[0][0] if matcher else None
            if matcher != [(value, value, expected_pc, value)] or targets != expected_dispatch(case):
                raise ValueError((case, matcher, targets))
            print(json.dumps({"tile": tile, "coin_above": coin, "matcher": value,
                              "targets": targets}), file=sys.stderr)
    print(f"{len(TILES)} paired coin-above cases matched")


def check(rom, observations):
    prg = read_rom(rom)[16:16 + 32768]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError(f"{rom}: unexpected NTSC PRG fingerprint")
    check_probe(prg)
    cpu = MPU(memory=Memory(prg))
    check_coin_above(cpu)
    indices = defaultdict(set)
    addresses = defaultdict(set)
    counts = Counter()
    targets_seen = Counter()
    accesses = set()
    for case in bounded_cases():
        before, after, writes, targets = execute(cpu, case)
        protected = [write for write in writes if write[2] in PROTECTED]
        if protected or before != after:
            raise ValueError(f"bounded fixture {case} touched horizontal state: {protected}")
        if targets != expected_dispatch(case):
            raise ValueError(f"bounded fixture {case} reached wrong dispatch targets: {targets}")
        counts[case.entry] += 1
        targets_seen.update(targets)
        for pc, address, physical, _, index in writes:
            if index is not None:
                register, value = index
                key = case.entry, pc, register
                indices[key].add(value)
                addresses[key].add(physical)
                accesses.add((1, pc, value, address))

    for (entry, pc, register), values in sorted(indices.items()):
        physical = addresses[entry, pc, register]
        print(json.dumps({
            "entry": f"{entry:04x}", "pc": f"{pc:04x}", "register": register,
            "index_min": min(values), "index_max": max(values), "index_count": len(values),
            "physical_min": f"{min(physical):04x}", "physical_max": f"{max(physical):04x}",
        }), file=sys.stderr)
    alias_count = 0
    for label, case, expected_address, expected_pc in aliases():
        before, after, writes, _ = execute(cpu, case)
        matches = [
            (pc, address, value, index)
            for pc, address, physical, value, index in writes
            if physical == expected_address and (expected_pc is None or pc == expected_pc)
        ]
        field = PROTECTED.index(expected_address)
        if not matches or before[field] == after[field]:
            raise ValueError(f"{label}: expected alias write and horizontal change")
        pc, address, value, index = matches[0]
        accesses.add((0, pc, index[1], address))
        print(json.dumps({
            "alias": label, "pc": f"{pc:04x}", "bus_address": f"{address:04x}",
            "physical_address": f"{expected_address:04x}", "value": value, "index": index,
        }), file=sys.stderr)
        alias_count += 1
    if observations:
        with observations.open("w") as out:
            for accepted, pc, index, address in sorted(accesses):
                offset = pc - 0x8000
                print(accepted, pc, *prg[offset:offset + 3], index, address, file=out)
    print(f"{rom}: {counts[HEAD]} bounded head and {counts[COIN]} bounded coin cases; "
          f"{len(targets_seen)} indirect targets; {alias_count} alias controls detected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    parser.add_argument("--observations", type=Path, help="local input for check-head-writes.lean")
    args = parser.parse_args()
    try:
        check(args.rom, args.observations)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
