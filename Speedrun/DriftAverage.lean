import Speedrun.DriftChain

namespace Speedrun.Warps.Skid.BurstSteps
open Offsets

variable {x v : Nat → Int} {f : Nat → Nat} {l b : Nat}

/-- Split at the last reset. Neither a release nor a bound on
the total distance is needed. -/
theorem average (steps : BurstSteps x v f l b) (slow : v l ≤ 255)
    (time : l+k ≤ b) (short : k ≤ 16) :
    x (l+k)-x l ≤ 256*(k : Int) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    cases k with
    | zero => simp
    | succ k =>
      obtain ⟨i,lo,hi,low,above⟩ := lastBelow (z := 256) (Nat.le_add_right l k)
        (by omega : v l < 256)
      have pre := ih (i-l) (by omega) (by omega) (by omega)
      rw [show l+(i-l) = i by omega] at pre
      rw [Nat.add_succ,Nat.succ_eq_add_one]
      let j : Fin 16 := ⟨l+k-i,by omega⟩
      have eq : i+j.val = l+k := by dsimp [j]; omega
      have run := steps.run lo (by omega) (by omega : i+j.val ≤ b) (by omega)
        (fun t left right ↦ above t left (by omega))
      have upper := (steps.speed lo (by omega) (by omega : i+j.val ≤ b) (by omega)).1
      rw [eq] at run upper
      obtain ⟨w,step,out,move,stop,wall⟩ := steps (l+k) (by omega) (by omega)
      have := step.gain
      have bound : x (l+k+1)-x (l+k) ≤ max 256 (16*((ceiling j.val+456)/256)) := by
        by_cases reset : v (l+k+1) ≤ 255
        · by_cases high : 2816 ≤ v (l+k)
          · have := wall reset high
            omega
          have := stop reset (by omega)
          omega
        have := move (by omega)
        omega
      have table : ∀ n : Fin 16, distance n.val + max 256 (16*((ceiling n.val+456)/256))
          ≤ 256*((n.val : Int)+1) := by decide
      have := table j
      omega

end Speedrun.Warps.Skid.BurstSteps
#print axioms Speedrun.Warps.Skid.BurstSteps.average
