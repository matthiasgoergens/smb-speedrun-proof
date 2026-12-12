# /// script
# dependencies = ["py65==1.2.0"]
# ///
"""Compare isolated NTSC acceleration and animation calls with Lean."""

import argparse
from dataclasses import astuple, dataclass
import hashlib
from itertools import product
from pathlib import Path
import subprocess
import tempfile

from py65.devices.mpu6502 import MPU

from replay import read_rom


PRG_DIGEST = "5374abb64cfb9b5d961856c60166cedc55859164cf2b8867730e144fa2bdd594"
SELECTOR, ANIMATION = 0xB51C, 0xB58F
SET_TIMER, DOUBLE_ADDER, RESET_SPEED = 0xB559, 0xB585, 0xB5BA

LEAN_DRIVER = r"""
import Speedrun.AccelModel

open Speedrun.NES Speedrun.World11.Accel

def flag (b : Bool) : Nat := if b then 1 else 0

def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    let some [call, speed, force, pad, grounded, air, face, moving, running, timer] :=
      (line.trimAscii.toString.splitOn " ").mapM String.toNat?
      | throw (IO.userError s!"invalid case {line}")
    let v : Velocity := ⟨⟨speed % 256, by omega⟩, ⟨force % 256, by omega⟩⟩
    let s : Frame := ⟨0, v, face, moving, running, timer, false⟩
    let i : Input := ⟨pad, grounded != 0, air != 0⟩
    if call = 0 then
      let mode := s.mode i
      let p := physics false mode s.fast false s.turn
      let fast : Int := if mode = .run then -1 else flag s.fast
      let resultTimer := if s.refresh i then 10 else timer - 1
      IO.println (s!"{flag (decide (mode = .run))} {fast} {flag (s.refresh i)} {flag s.turn} " ++
        s!"{p.left.val} {p.right.val} {p.adder} {resultTimer}")
    else
      let w := s.base i
      let stepTimer : Nat := if s.magnitude >= 28 then 2 else if s.magnitude >= 14 then 4 else 7
      let m := if s.skid i then face else moving
      IO.println s!"{flag (s.skid i)} {w.speed.val} {w.force.val} {s.nextRunning i} {m} {stepTimer}"
"""


@dataclass(frozen=True)
class Case:
    routine: int
    speed: int
    force: int
    pad: int
    grounded: int
    air: int
    face: int
    moving: int
    running: int
    timer: int


def selector_cases():
    speeds = (0, 1, 24, 25, 26, 32, 33, 34, 40, -1, -24, -25, -33, -40)
    pads = [lr | extra for lr in range(4) for extra in (0, 4, 64, 68)]
    for speed, force, pad, (grounded, air), face, moving, running, timer in product(
        speeds, (0, 255), pads, ((1, 0), (1, 1), (0, 1)), range(4), range(4),
        (0, 40), (0, 1, 2, 10),
    ):
        yield Case(0, speed % 256, force, pad, grounded, air, face, moving, running, timer)


def animation_cases():
    speeds = (0, 1, 9, 10, 11, 12, 13, 14, 15, 27, 28, 29, 39, 40, -1, -10, -11, -14, -28, -40)
    pads = [lr | extra for lr in range(4) for extra in (0, 4, 8, 16, 32, 64, 128, 132, 192)]
    for speed, force, pad, face, moving, running in product(
        speeds, (0, 255), pads, range(4), range(4), (0, 1, 40),
    ):
        yield Case(1, speed % 256, force, pad, 1, 0, face, moving, running, 0)


def run(cpu, entry):
    cpu.pc = entry
    cpu.sp = 0xFD
    cpu.p = cpu.UNUSED
    cpu.stPushWord(0x7FFF)
    refresh = turn = skid = False
    for _ in range(64):
        refresh |= cpu.pc == SET_TIMER
        turn |= cpu.pc == DOUBLE_ADDER
        skid |= cpu.pc == RESET_SPEED
        cpu.step()
        if cpu.pc == 0x8000 and cpu.sp == 0xFD:
            return refresh, turn, skid
    raise ValueError(f"routine at 0x{entry:04x} failed to return")


def observe(cpu, case):
    ram = cpu.memory
    ram[0x57], ram[0x0705] = case.speed, case.force
    signed_speed = (case.speed + 128) % 256 - 128
    ram[0x0700] = abs(signed_speed)
    ram[0x33], ram[0x45] = case.face, case.moving
    ram[0x0703] = case.running
    ram[0x06FC] = case.pad
    if case.routine == 1:
        # GetPlayerAnimSpeed is called by ordinary ground movement.
        _, _, skid = run(cpu, ANIMATION)
        return int(skid), ram[0x57], ram[0x0705], ram[0x0703], ram[0x45], ram[0x070C]

    ram[0x1D] = case.air
    ram[0x074E] = 1
    ram[0x0E] = 8
    ram[0x0A] = case.pad & 0xC0
    ram[0x0C] = 0 if case.grounded and case.pad & 4 else case.pad & 3
    # The NMI decrements the timer before this routine sees it.
    ram[0x0783] = max(0, case.timer - 1)
    refresh, turn, _ = run(cpu, SELECTOR)
    adder = ram[0x0701] * 256 + ram[0x0702]
    is_run = ram[0x0450] == 0xD8
    fast = -1 if is_run else int(adder == (416 if turn else 208))
    return (
        int(is_run), fast, int(refresh), int(turn), ram[0x0450], ram[0x0456], adder, ram[0x0783],
    )


def lean_results(cases):
    with tempfile.TemporaryDirectory(prefix="smb-accel-calls-") as directory:
        driver = Path(directory) / "Main.lean"
        driver.write_text(LEAN_DRIVER)
        lines = "".join(" ".join(map(str, astuple(case))) + "\n" for case in cases)
        result = subprocess.run(
            ["nice", "ionice", "lake", "env", "lean", "--run", str(driver)],
            input=lines, capture_output=True, text=True, check=False,
        )
        if result.returncode:
            raise ValueError(f"Lean driver failed:\n{result.stdout}{result.stderr}")
        results = [tuple(map(int, line.split())) for line in result.stdout.splitlines()]
        if len(results) != len(cases):
            raise ValueError(f"Lean returned {len(results)} rows for {len(cases)} cases")
        return results


def main(rom):
    prg = read_rom(rom)[16:16 + 32768]
    if hashlib.sha256(prg).hexdigest() != PRG_DIGEST:
        raise ValueError(f"{rom}: unexpected NTSC PRG fingerprint")
    cpu = MPU()
    cpu.memory[0x8000:] = prg
    selectors = list(selector_cases())
    animations = list(animation_cases())
    mutations = (
        (0xB528, 25, 26, Case(0, 25, 0, 0, 0, 1, 1, 1, 0, 0), 0),
        (0xB5B7, 11, 10, Case(1, 10, 255, 2, 1, 0, 1, 1, 0, 0), 0),
        (0xB595, 28, 29, Case(1, 28, 0, 1, 1, 0, 1, 1, 40, 0), 3),
    )
    cases = selectors + animations + [case for _, _, _, case, _ in mutations]
    expected = lean_results(cases)
    for case, model in zip(cases, expected):
        observed = observe(cpu, case)
        if observed != model:
            raise ValueError(f"{case}: ROM {observed}, Lean {model}")
    for (address, original, mutated, case, column), model in zip(
        mutations, expected[-len(mutations):],
    ):
        if cpu.memory[address] != original:
            raise ValueError(f"mutation control byte changed at 0x{address:04x}")
        cpu.memory[address] = mutated
        try:
            observed = observe(cpu, case)
        finally:
            cpu.memory[address] = original
        if observed[column] == model[column]:
            raise ValueError(f"mutation control at 0x{address:04x} had no expected effect")
    print(f"{rom}: {len(selectors)} selector and {len(animations)} animation cases matched Lean; "
          f"{len(mutations)} boundary mutations detected")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rom", type=Path)
    args = parser.parse_args()
    try:
        main(args.rom)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
