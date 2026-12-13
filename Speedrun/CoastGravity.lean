import Speedrun.CoastPhase
import Speedrun.Impede

namespace Speedrun.Warps.Skid
open Selector NES

/-- Vertical integration through the store to $CE. The branch on
speed sign changes the page extension, leaving the pixel unchanged. -/
def yAdder (m : RAM) :=
  let frac := arithmetic (m 0x416) (m 0x433) true false
  (arithmetic (m 0x9f) (m 0xce) true frac.2).1

def GravityCode (rom : ROM) :=
  ∀ (s : CPU) (test : Byte → Bool),
    execute rom (.before 0xbfef) (fun t ↦ test (t.ram 0xce)) 16 0xbfd7 s 0 [] =
      choose (inv (s.ram 0x9f).msb) (test (yAdder s.ram)) (test (yAdder s.ram))

def verticalSpeed (m : RAM) : Int :=
  256 * signedByte (m 0x9f).toFin + (m 0x433).toNat

/-- Include updates without integration. On a gravity call use the
speed after any jump initialisation and before acceleration. -/
def VerticalMove (rom : ROM) (y z : Nat) (v : Int) (frac : Nat) :=
  (z = y ∧ v = 0) ∨ ∃ s : CPU, (s.ram 0xce).toNat = y ∧ verticalSpeed s.ram = v ∧
    (s.ram 0x416).toNat = frac ∧
    execute rom (.before 0xbfef) (fun t ↦ decide ((t.ram 0xce).toNat = z))
      16 0xbfd7 s 0 [] = true

theorem VerticalMove.pageBounds (code : GravityCode rom) (move : VerticalMove rom y z v frac)
    (low : 5 ≤ y) (high : y ≤ 176) (speed : HeightSpeed v frac) :
    y ≤ z+5 ∧ z ≤ y+5 ∧ (0 ≤ v → y ≤ z) ∧ (v ≤ 0 → z ≤ y) := by
  obtain ⟨up,down⟩ := speed
  rcases move with ⟨rfl,_⟩ | ⟨s,rfl,rfl,rfl,run⟩
  · omega
  rw [code s (fun b ↦ decide (b.toNat = z))] at run
  simp only [choose,ite_self,decide_eq_true_eq] at run
  have sign (b : Byte) : signedByte b.toFin = b.toNat ∨
      signedByte b.toFin = (b.toNat : Int) - 256 := by
    revert b
    decide +kernel
  have h := sign (s.ram 0x9f)
  have bit (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp only [yAdder,arithmetic,↓reduceIte,BitVec.toNat_ofNat,bit,
    decide_eq_true_eq] at run
  unfold verticalSpeed at *
  simp only [Bool.false_eq_true,↓reduceIte] at run
  repeat' split at run
  all_goals omega

theorem VerticalMove.bounds (code : GravityCode rom) (move : VerticalMove rom y z v frac)
    (low : 73 ≤ y) (high : y ≤ 176) (speed : HeightSpeed v frac) :
    y ≤ z+5 ∧ z ≤ y+5 ∧ (0 ≤ v → y ≤ z) ∧ (v ≤ 0 → z ≤ y) := by
  exact move.pageBounds code (by omega) high speed

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.VerticalMove.bounds
