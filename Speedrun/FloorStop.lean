import Speedrun.WallCells
import Speedrun.BandLanding

namespace Speedrun.Warps.Skid.PadMotion.Sites
open Selector Draw NES

def onFloor (s : CPU) (p y : Nat) :=
  ((atProbe s p y).store 0x70e 0).store 0x68d 0x54

/-- With both feet over column 29, follow the floor path through
the down-pipe check. No coin, direction or button values are fixed. -/
def FloorStopCode (rom : ROM) :=
  ∀ s p y test, 461 ≤ p → p < 468 → 176 ≤ y → y ≤ 180 →
    bandStop rom 0x54 (onFloor s p y) test =
      choose (s.ram 0x9f).msb false
        (choose (equal (mask (s.ram 0x0b) 4) 0) (test 0 0) (test 0 0))

/-- No foot transfer into the wall handler from an empty floor
cell, including the two offsets beyond the landing window. -/
def GapCode (rom : ROM) :=
  ∀ s p y, 462 ≤ p → p < 468 → 181 ≤ y → y ≤ 182 →
    feet rom ((atProbe s p y).store 0x68d 0) (fun _ ↦ true) = false

/-- Between the two probes, allow arbitrary clears and changes
elsewhere. In particular, the coin need not survive. -/
def NoRefill (m n : RAM) := n 0x68d = 0 ∨ n 0x68d = m 0x68d

theorem NoRefill.trans (a : NoRefill m n) (b : NoRefill n t) : NoRefill m t := by
  unfold NoRefill at *
  grind

theorem NoRefill.edit (p : Nat) (v : Byte) (safe : p ≠ 0x68d ∨ v = 0) :
    NoRefill m (fun j ↦ if j = p then v else m j) := by
  unfold NoRefill
  grind

theorem NoRefill.paint (draw : Paint rom c m n) (past : 29 < c) (early : c < 61) :
    NoRefill m n := by
  rw [Paint,ite_eq_right (by omega : c ≠ 29)] at draw
  induction draw with
  | start => exact .inr rfl
  | put _ i valid v ih =>
    apply ih.trans
    exact edit _ _ (.inl (by unfold address; omega))

/-- By the time the parser can spend this much scroll credit it
cannot draw column 29 again. Include any skipped parser call. -/
theorem NoRefill.gate {s : CPU}
    (path : FieldTo rom last initial edge (s.ram 0x73d).toNat loss c (s.ram 0x71f).toNat m)
    (paid : 96 + (s.ram 0x73d).toNat + loss < edge) (early : edge < 608)
    (effect : if WarpGate.dispatched s = 0x93fc then Paint rom c m n else m = n) :
    NoRefill m n := by
  split at effect
  · rename_i dispatched
    obtain ⟨meter,balance⟩ := path.balance
    have parity := WarpGate.aligned meter
    have small := WarpGate.valid meter
    have draw : (s.ram 0x71f).toNat = 0 ∨ (s.ram 0x71f).toNat = 4 := by
      unfold WarpGate.dispatched at dispatched
      split at dispatched
      · exact (show ∀ b : Byte, b.toNat < 8 →
          AreaCycle.target (AreaCycle.index (AreaCycle.task b)).toNat = 0x93fc →
          b.toNat = 0 ∨ b.toNat = 4 by decide +kernel) _ small dispatched
      contradiction
    apply paint effect (by omega) (by omega)
  subst n
  exact .inr rfl

/-- The same impact prefix that pays for the original column
also prevents a subsequent parser call from refilling the gap. -/
theorem NoRefill.impact {s : CPU}
    (path : FieldTo rom last initial edge (s.ram 0x73d).toNat loss c (s.ram 0x71f).toNat m)
    (prefixRun : FreezeSearch.Series x a lead 0)
    (cap : ∀ i < a, x (i+1) ≤ x i + 640)
    (hit : x (a+1) - x a ≤ 384) (left : 466*256 ≤ x (a+1))
    (camera : x a/256 - lead ≤ edge) (visible : edge < 474)
    (credit : (s.ram 0x73d).toNat + loss ≤ 255)
    (effect : if WarpGate.dispatched s = 0x93fc then Paint rom c m n else m = n) :
    NoRefill m n := by
  have := (FreezeSearch.locate prefixRun cap).2.2.1 rfl
  exact gate path (by omega) (by omega) effect

/-- If the landing path runs, match both speed stores to the
next pad frame. A path exiting earlier makes no speed promise. -/
def Prior (rom : ROM) (start t : RAM) :=
  ∃ s : CPU, NoRefill s.ram t ∧
    461*256 ≤ coord s.ram ∧ coord s.ram < 468*256 ∧
    176 ≤ (s.ram 0xce).toNat ∧ (s.ram 0xce).toNat ≤ 180 ∧
    s.ram 0xeb = 14 ∧ s.ram 0x70e = 0 ∧ (s.ram 0x9f).msb = false ∧
    (bandStop rom 0x54 s (fun _ _ ↦ true) = false ∨
      bandStop rom 0x54 s (fun b f ↦ b == start 0x9f && f == start 0x433) = true)

theorem Prior.stops {start : RAM} (code : FloorStopCode rom) (prior : Prior rom start t)
    (solid : t 0x68d = 0x54) : verticalSpeed start = 0 := by
  obtain ⟨s,link,lo,hi,low,high,size,spring,down,path⟩ := prior
  have tile : s.ram 0x68d = 0x54 := by unfold NoRefill at link; grind
  let p := (coord s.ram / 256).toNat
  have page : s.ram 0x6d = 1 ∧ s.ram 0x86 = BitVec.ofNat 8 (p-256) := by
    unfold p
    simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin] at *
    constructor <;> rw [← BitVec.toNat_inj] <;> simp <;> omega
  have same : onFloor s p (s.ram 0xce).toNat = s := by
    have h : s.ram 0xce = BitVec.ofNat 8 (s.ram 0xce).toNat := by simp
    unfold onFloor atProbe
    simp only [sameStore _ _ _ page.1,sameStore _ _ _ page.2,sameStore _ _ _ size,
      sameStore _ _ _ h,sameStore _ _ _ spring,sameStore _ _ _ tile]
  have eq := fun test ↦ code s p _ test (by omega) (by omega) low high
  simp only [same,down,choose,ite_self,Bool.false_eq_true,↓reduceIte] at eq
  rw [eq,eq] at path
  simp at path
  rw [verticalSpeed,← path.1,← path.2]
  rfl

end Speedrun.Warps.Skid.PadMotion.Sites
#print axioms Speedrun.Warps.Skid.PadMotion.Sites.NoRefill.impact
#print axioms Speedrun.Warps.Skid.PadMotion.Sites.Prior.stops
