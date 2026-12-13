import Speedrun.ResetRetreat

namespace Speedrun.Warps.Skid
open Offsets

/-- Acceleration cannot buy even three consecutive positive speed
bytes before a backwards correction within the available budget. -/
theorem BackMove.retreat (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (time : b-(a+1) ≤ 15) (quiet : ¬ FastFour x v (a+1) b)
    (budget : slip x a b ≤ 927) (lo : a+1 ≤ t) (hi : t < b)
    (back : BackMove x v t) : x (t+1)-x t ≤ -160 := by
  obtain ⟨p,rp,pt,low,above⟩ := lastBelow (z:=256) lo (by omega : v (a+1) < 256)
  have pre := steps.interval start time quiet (Nat.le_refl _) rp (by omega)
  unfold slip at budget
  have run (k : Nat) (h : p+k ≤ t) :=
    steps.run rp (by omega) (by omega : p+k ≤ b) (by omega) (fun j l r ↦ above j l (by omega))
  by_cases long : p+6 ≤ t
  · have five := run 5 (by omega)
    rw [show BurstSteps.distance 5 = 448 by decide] at five
    have sixth := (steps.resetLimits start time quiet (by omega : a+1 ≤ p+5) (by omega)).2
      (fun reset ↦ by have := reset.1; have := above (p+5+1) (by omega) long; omega)
    rw [show p+5+1 = p+6 by omega] at sixth
    have tail := steps.interval start time quiet (by omega : a+1 ≤ p+6) (by omega : p+6 ≤ b) (Nat.le_refl _)
    omega
  have speed := (steps.speed rp (by omega) (by omega : p+(t-p) ≤ b) (by omega)).1
  rw [show p+(t-p)=t by omega] at speed
  unfold BurstSteps.ceiling at speed
  have retreat := back.2
  have tail := steps.interval start time quiet (by omega : a+1 ≤ t+1) hi (Nat.le_refl _)
  by_cases four : p+4 ≤ t
  · have gain := run 4 four
    rw [show BurstSteps.distance 4 = 304 by decide] at gain
    have rest := steps.interval start time quiet (by omega : a+1 ≤ p+4) four (by omega)
    omega
  by_cases three : p+3 = t
  · have gain := run 3 (by omega)
    rw [show BurstSteps.distance 3 = 192 by decide,three] at gain
    omega
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BackMove.retreat
