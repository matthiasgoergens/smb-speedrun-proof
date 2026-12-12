import Speedrun.Selector

namespace Speedrun.Selector.Buffer

/-- Finish a block probe's column calculation and run GetBlockBufferAddr.
At JSR the caller's PHA is pending. The callee uses its own paired
PHA/PLA. Neither reads below its saved accumulator. -/
def probe (rom : ROM) (s : CPU) (x saved : Byte) (test : Byte → Byte → Bool) :=
  execute rom (.call 0xe408 0x9be1) (fun t =>
    execute rom .rts (fun u => test (u.ram 6) (u.ram 7)) 16 0x9be1 t x [])
    5 0xe404 s x [saved]

def column (a : Byte) :=
  let i := a >>> 1 >>> 1 >>> 1
  let bank := i >>> 1 >>> 1 >>> 1 >>> 1
  let offset : Byte := if bank = 0 then 0 else 0xd0
  (arithmetic (mask i 15) offset true false).1

def Code (rom : ROM) : Prop :=
  ∀ s x saved test, probe rom s x saved test =
    test (column (BitVec.ofNat 8 (s.a.toNat / 2 + 128 * s.carry.toNat))) 5

theorem pointer {rom : ROM} (code : Code rom) (s : CPU) (x saved : Byte) :
    probe rom s x saved (fun lo hi =>
      hi == 5 && (lo.toNat < 16 || (208 ≤ lo.toNat && lo.toNat < 224))) = true := by
  rw [code]
  generalize BitVec.ofNat 8 (s.a.toNat / 2 + 128 * s.carry.toNat) = a
  revert a
  decide +kernel

end Speedrun.Selector.Buffer
