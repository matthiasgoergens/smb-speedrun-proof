import Speedrun.DriftCount

namespace Speedrun.Warps.Skid

/-- A gain above 64 ending with a positive speed byte can use at most
three consecutive accelerations. The third reaches at most six
sixteenths of a pixel, even if the drift started much earlier. -/
theorem BurstSteps.resetLimits (steps : BurstSteps x v f l b) (start : v l ≤ 255)
    (time : b-l ≤ 15) (quiet : ¬ FastFour x v l b) (lo : l ≤ t) (hi : t < b) :
    x (t+1)-x t ≤ 256 ∧ (¬ LargeReset x v t → x (t+1)-x t ≤ 96) := by
  obtain ⟨reset,positive,_⟩ :=
    steps.move (Nat.le_refl l) start (by omega : l+(t-l) < b) (by omega)
  rw [show l+(t-l) = t by omega] at reset positive
  by_cases gain : x t+64 < x (t+1)
  · by_cases slow : v (t+1) ≤ 255
    · exact ⟨reset slow,fun absent ↦ (absent ⟨slow,gain⟩).elim⟩
    obtain ⟨i,left,right,low,above⟩ :=
      lastBelow (by omega : l ≤ t+1) (by omega : v l < 256)
    have short : t+1-i ≤ 3 := by
      apply Nat.le_of_not_gt
      intro long
      exact quiet ⟨t,by omega,hi,gain,fun j a b ↦ above j (by omega) b⟩
    have speed := (steps.speed left (by omega) (by omega : i+(t+1-i) ≤ b) (by omega)).1
    rw [show i+(t+1-i) = t+1 by omega] at speed
    unfold ceiling at speed
    have := positive (by omega)
    omega
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BurstSteps.resetLimits
