import Speedrun.DriftEndpoint

namespace Speedrun.Warps.Skid
open BurstSteps

/-- Any positive-speed suffix loses at least 224 subpixels, even
if its final moves gain more than a pixel each. -/
theorem BurstSteps.endSlow (steps : BurstSteps x v f l b) (slow : v l ≤ 255)
    (lo : l ≤ j) (hi : j ≤ b) (short : j-l ≤ 15)
    (tight : 256*((j:Int)-l) - (x j-x l) ≤ 223) : v j ≤ 255 := by
  obtain ⟨i,start,stop,low,above⟩ := lastBelow (z := 256) lo (by omega : v l < 256)
  by_cases same : i = j
  · subst i; omega
  have pre := steps.average slow (by omega : l+(i-l) ≤ b) (by omega)
  rw [show l+(i-l) = i by omega] at pre
  have post := steps.run start (by omega) (by omega : i+(j-i) ≤ b) (by omega)
    (fun t left right ↦ above t left (by omega))
  rw [show i+(j-i) = j by omega] at post
  have table : ∀ k : Fin 16, 0 < k.val → distance k.val + 224 ≤ 256*(k.val:Int) := by decide
  have := table ⟨j-i,by omega⟩ (by simp; omega)
  simp only at this
  omega

theorem BurstSteps.tight (steps : BurstSteps x v f l b) (slow : v l ≤ 255)
    (lo : l ≤ b) (short : b-l ≤ 15)
    (budget : 256*((b:Int)-l) - (x b-x l) ≤ 223) :
    ∀ t, l ≤ t → t < b → v (t+1) ≤ 255 ∧ 33 ≤ x (t+1)-x t ∧ x (t+1)-x t ≤ 256 := by
  have paid (k : Nat) (len : k ≤ b-l) :
      256*(((b-k:Nat):Int)-l) - (x (b-k)-x l) ≤ 223 := by
    induction k with
    | zero => simpa using budget
    | succ k ih =>
      have prev := ih (by omega)
      have reset := steps.endSlow slow (by omega : l ≤ b-k) (by omega) (by omega) prev
      have cap := (steps.move (Nat.le_refl _) slow
        (by omega : l+(b-k-1-l) < b) (by omega)).1
      rw [show l+(b-k-1-l) = b-(k+1) by omega,show b-(k+1)+1 = b-k by omega] at cap
      have := cap reset
      omega
  intro t start finish
  have prefixPaid := paid (b-(t+1)) (by omega)
  rw [show b-(b-(t+1)) = t+1 by omega] at prefixPaid
  have stop := steps.endSlow slow (by omega : l ≤ t+1) (by omega) (by omega) prefixPaid
  have pre := steps.average slow (by omega : l+(t-l) ≤ b) (by omega)
  have cap := (steps.move (Nat.le_refl _) slow (by omega : l+(t-l) < b) (by omega)).1
  rw [show l+(t-l) = t by omega] at pre cap
  exact ⟨stop,by omega,cap stop⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BurstSteps.tight
