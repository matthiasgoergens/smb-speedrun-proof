import Speedrun.CoastCeiling

namespace Speedrun.Warps.Skid
open Selector

/-- The overhead brick at the first probe of a jump from inside
column 30. The landing row determines the tile one row above it. -/
def lowerSetup (s : CPU) (pixel base y : Nat) (used : Bool) : CPU :=
  let t := (s.store 0x6d 1).store 0x86 (BitVec.ofNat 8 (pixel-256))
  { (t.store 0xce (BitVec.ofNat 8 y)).store (0x64e+base-144) (if used then 0x23 else 0x52)
    with y := 14 }

def LowerHeadCode (rom : ROM) :=
  (∀ s pixel base y used route test, 472 ≤ pixel → pixel ≤ 487 →
    (base = 144 ∨ base = 160 ∨ base = 176) → (y+4 = base ∨ y+5 = base) →
    ceilingPath rom (lowerSetup s pixel base y used) used route test =
      ceilingChoice s used route test) ∧
  ∀ s slot test, slot = 0 ∨ slot = 1 → ceilingReturn rom s slot test = test 0

def LowerHead (rom : ROM) (pixel base y : Nat) (out : Byte) :=
  CeilingSeen rom (fun s ↦ lowerSetup s pixel base y) out

theorem LowerHead.stopped (code : LowerHeadCode rom)
    (contact : LowerHead rom pixel base y out)
    (lo : 472 ≤ pixel) (hi : pixel ≤ 487) (row : base = 144 ∨ base = 160 ∨ base = 176)
    (rise : y+4 = base ∨ y+5 = base) :
    out.msb = false := by
  exact CeilingSeen.stopped contact
    (fun s used route test ↦ code.1 s pixel base y used route test lo hi row rise) code.2

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.LowerHead.stopped
