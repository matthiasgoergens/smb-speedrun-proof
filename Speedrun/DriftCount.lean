import Speedrun.DriftChain

namespace Speedrun.Warps.Skid
open Offsets

/-- Count gains over a quarter pixel which end without a positive
speed byte. The counter starts immediately after impact. -/
def resetCount (x v : Nat → Int) (l : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => resetCount x v l k +
      if v (l+k+1) ≤ 255 ∧ x (l+k)+64 < x (l+k+1) then 1 else 0

/-- Four consecutive positive speed bytes ending with a gain of
more than a quarter pixel. No condition on the prior three gains. -/
def FastFour (x v : Nat → Int) (l b : Nat) :=
  ∃ t, l+3 ≤ t ∧ t < b ∧ x t+64 < x (t+1) ∧
    ∀ i, t-2 ≤ i → i ≤ t+1 → 256 ≤ v i

variable {x v : Nat → Int} {f : Nat → Nat} {l b : Nat}

theorem resetCount.mono (x v : Nat → Int) (l : Nat) (order : i ≤ j) :
    resetCount x v l i ≤ resetCount x v l j := by
  induction order with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [resetCount]; omega

/-- Charge 64 per move plus 192 per large reset. A block of
one, two or three positive speeds gains at most 32, 96 or 192.
A later gain above 64 would witness FastFour. -/
theorem BurstSteps.countBound (steps : BurstSteps x v f l b)
    (start : v l ≤ 255) (time : l+k ≤ b) (short : k ≤ 15)
    (quiet : ¬ FastFour x v l b) :
    x (l+k) - x l ≤ 64*(k : Int) + 192*(resetCount x v l k : Int) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp [resetCount]
    | succ k =>
      have prior := ih k (by omega) (by omega) (by omega)
      have count := resetCount.mono x v l (by omega : k ≤ k+1)
      rw [Nat.add_succ,Nat.succ_eq_add_one]
      by_cases small : x (l+k+1) - x (l+k) ≤ 64
      · omega
      by_cases reset : v (l+k+1) ≤ 255
      · have := (steps.move (Nat.le_refl l) start (by omega : l+k < b) short).1 reset
        rw [resetCount,ite_eq_left (And.intro reset (by omega))]
        omega
      obtain ⟨i,lo,hi,slow,above⟩ := lastBelow (z := 256) (Nat.le_add_right l k)
        (by omega : v l < 256)
      have pos (j : Nat) (left : i < j) (right : j ≤ l+k+1) : 256 ≤ v j := by
        by_cases earlier : j ≤ l+k
        · exact above j left earlier
        rw [show j = l+k+1 by omega]
        omega
      have len : l+k+1-i ≤ 3 := by
        apply Nat.le_of_not_gt
        intro long
        exact quiet ⟨l+k,by omega,by omega,by omega,fun j a b ↦ pos j (by omega) b⟩
      have pre := ih (i-l) (by omega) (by omega) (by omega)
      rw [show l+(i-l) = i by omega] at pre
      have := resetCount.mono x v l (by omega : i-l ≤ k)
      have run := steps.run lo (by omega) (by omega : i+(l+k+1-i) ≤ b)
        (by omega) (fun j a b ↦ pos j a (by omega))
      rw [show i+(l+k+1-i) = l+k+1 by omega] at run
      have table : ∀ j : Fin 4, BurstSteps.distance j.val ≤ 64*(j.val : Int) := by decide
      have d : BurstSteps.distance (l+k+1-i) ≤ 64*((l+k+1-i : Nat) : Int) :=
        table ⟨_,by omega⟩
      omega

/-- The wall and recovery deadlines force repeated large resets
unless a fast four-move stretch occurs. -/
theorem BurstSteps.deep (steps : BurstSteps x v f (a+1) b)
    (start : v (a+1) ≤ 255) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (right : x (a+1) < 469*256)
    (deadline : a = 200 → b = 213 → 477*256 ≤ x b → x b < 478*256 → lost x b ≤ 14112) (quiet : ¬ FastFour x v (a+1) b) :
    let c := resetCount x v (a+1) (b-a-1)
    (477*256 ≤ x b → 8 ≤ c) ∧ (478*256 ≤ x b → 9 ≤ c) ∧
    (479*256 ≤ x b → 10 ≤ c) := by
  have pre := candidate.2.2.1 s opening
  have hit := candidate.1.1
  have length := candidate.1.2.2.1
  have time := (shortlist candidate opening).1
  have endTime : a+1+(b-a-1) = b := by omega
  have bound := steps.countBound start (by omega : a+1+(b-a-1) ≤ b) (by omega) quiet
  rw [endTime] at bound
  have post := candidate.2.1
  obtain ⟨_,_,_,_,_,_,_,_,r,g,trace,_⟩ := candidate.1
  have cost := (pairedRecovery trace).2
  unfold lost at pre deadline post cost
  dsimp only
  refine ⟨?_,?_,?_⟩ <;> intro far <;> by_cases early : a ≤ 199 <;> omega

def LargeReset (x v : Nat → Int) (t : Nat) :=
  v (t+1) ≤ 255 ∧ x t+64 < x (t+1)

/-- The first and last counted updates have at least count−1
moves between their indices, even if the drift reverses. -/
theorem resetCount.span (many : 1 ≤ resetCount x v l k) :
    ∃ i j, l ≤ i ∧ i + resetCount x v l k ≤ j+1 ∧ j < l+k ∧
      LargeReset x v i ∧ LargeReset x v j := by
  induction k with
  | zero => simp [resetCount] at many
  | succ k ih =>
    rw [resetCount] at many ⊢
    split at many
    · rename_i hit
      rw [ite_eq_left hit]
      by_cases prior : 1 ≤ resetCount x v l k
      · obtain ⟨i,j,lo,gap,hi,first,_⟩ := ih prior
        exact ⟨i,l+k,lo,by omega,by omega,first,hit⟩
      exact ⟨l+k,l+k,by omega,by omega,by omega,hit,hit⟩
    · rename_i miss
      rw [ite_eq_right miss]
      obtain ⟨i,j,lo,gap,hi,first,last⟩ := ih (by omega)
      exact ⟨i,j,lo,by omega,by omega,first,last⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BurstSteps.countBound
#print axioms Speedrun.Warps.Skid.BurstSteps.deep
#print axioms Speedrun.Warps.Skid.resetCount.span
