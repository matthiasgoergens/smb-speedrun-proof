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

/-- Count on opposite sides of the retreat separately. The end can
be the release or the last exit before leaving the checked strip. -/
theorem BurstSteps.splitCount (steps : BurstSteps x v f (a+1) c) (start : v (a+1) ≤ 255)
    (time : c-(a+1) ≤ 15) (quiet : ¬ FastFour x v (a+1) c)
    (initial : x (a+1) ≤ 640*(a:Int)-7792) (right : x (a+1) < 469*256)
    (cost : 640*(c:Int)-x c ≤ 14480) (far : 477*256 ≤ x c)
    (deadline : a = 200 → c = 213 → x c < 478*256 → 640*(c:Int)-x c ≤ 14112)
    (lo : a+1 ≤ d) (hi : d < c) (stop : v (d+1) ≤ 255) (drop : x (d+1)-x d ≤ -160) :
    let total := resetCount x v (a+1) (d-(a+1)) + resetCount x v (d+1) (c-(d+1))
    9 ≤ total ∧ (478*256 ≤ x c → 10 ≤ total) ∧ (479*256 ≤ x c → 11 ≤ total) := by
  have pre := steps.countBound start (by omega : a+1+(d-(a+1)) ≤ c) (by omega) quiet
  rw [show a+1+(d-(a+1))=d by omega] at pre
  have suffixSteps : BurstSteps x v f (d+1) c := fun t l h ↦ steps t (by omega) h
  have suffixQuiet : ¬ FastFour x v (d+1) c := by
    rintro ⟨t,l,h,gain,fast⟩
    exact quiet ⟨t,by omega,h,gain,fast⟩
  have post := suffixSteps.countBound stop (by omega : d+1+(c-(d+1)) ≤ c) (by omega) suffixQuiet
  rw [show d+1+(c-(d+1))=c by omega] at post
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> by_cases early : a ≤ 199 <;> by_cases late : c ≤ 213 <;> omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BackMove.retreat
#print axioms Speedrun.Warps.Skid.BurstSteps.splitCount
