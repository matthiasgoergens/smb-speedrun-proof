import Speedrun.ResetGap

namespace Speedrun.Warps.Skid
open Offsets

/-- A one-pixel backwards correction after at most 456 units of
acceleration, leaving no positive speed byte. -/
def BackMove (x v : Nat → Int) (t : Nat) :=
  v (t+1) ≤ 255 ∧ x (t+1)-x t ≤ 16*((max (v t) 0 + 456)/256)-256

def TwoBacks (x v : Nat → Int) (l b : Nat) :=
  ∃ d e, l ≤ d ∧ d < e ∧ e < b ∧ BackMove x v d ∧ BackMove x v e

theorem BurstSteps.backCost (steps : BurstSteps x v f l b) (start : v l ≤ 255)
    (time : b-l ≤ 15) (quiet : ¬ FastFour x v l b)
    (lo : l ≤ r) (le : r ≤ t) (hi : t < b) (slow : v r ≤ 255)
    (back : BackMove x v t) :
    x (t+1)-x r ≤ 256*((t:Int)+1-r)-480 := by
  obtain ⟨p,rp,pt,low,above⟩ := lastBelow (z:=256) le (by omega : v r < 256)
  have pre := steps.interval start time quiet lo rp (by omega)
  by_cases long : p+3 ≤ t
  · have gain := steps.run (by omega : l ≤ p) (by omega) (by omega : p+3 ≤ b)
      (by decide) (fun j h k ↦ above j h (by omega))
    rw [show distance 3 = 192 by decide] at gain
    have tail := steps.interval start time quiet (by omega : l ≤ p+3)
      (by omega : p+3 ≤ t+1) hi
    omega
  have retreat := back.2
  by_cases eq : p = t
  · subst p
    omega
  have run := steps.run (by omega : l ≤ p) (by omega) (by omega : p+(t-p) ≤ b)
    (by omega) (fun j h k ↦ above j h (by omega))
  have speed := (steps.speed (by omega : l ≤ p) (by omega) (by omega : p+(t-p) ≤ b)
    (by omega)).1
  rw [show p+(t-p)=t by omega] at speed run
  unfold ceiling at speed
  have table : ∀ n : Fin 3, distance n.val ≤ 64*(n.val:Int) := by decide
  have bound : distance (t-p) ≤ 64*((t-p:Nat):Int) := table ⟨_,by omega⟩
  omega

theorem retreatBudget (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (deadline : a = 200 → b = 213 → 477*256 ≤ x b → x b < 478*256 → lost x b ≤ 14112) :
    slip x a b ≤ 927 := by
  have pre := candidate.2.2.1 s opening
  have impact := candidate.1.1
  have post := candidate.2.1
  obtain ⟨_,_,_,_,_,_,_,_,r,g,trace,_⟩ := candidate.1
  have cost := (pairedRecovery trace).2
  unfold lost at pre post cost deadline
  unfold slip
  by_cases early : a ≤ 199 <;> by_cases late : b ≤ 213 <;> omega

theorem TwoBacks.excluded (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (deadline : a = 200 → b = 213 → 477*256 ≤ x b → x b < 478*256 → lost x b ≤ 14112)
    (quiet : ¬ FastFour x v (a+1) b) (backs : TwoBacks x v (a+1) b) : False := by
  obtain ⟨d,e,lo,lt,hi,first,second⟩ := backs
  have time := (shortlist candidate opening).1
  have one := steps.backCost start time quiet (Nat.le_refl _) lo (by omega) start first
  have two := steps.backCost start time quiet (by omega : a+1 ≤ d+1) lt hi first.1 second
  have tail := steps.interval start time quiet (by omega : a+1 ≤ e+1) hi (by omega)
  have loss : 960 ≤ slip x a b := by unfold slip; omega
  have := retreatBudget candidate opening right far deadline
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.TwoBacks.excluded
