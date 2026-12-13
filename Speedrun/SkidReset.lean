import Speedrun.FreezeSearch

namespace Speedrun.Warps.Skid
open Offsets

/-- A reset on moves four through nine costs at least 7,552 subpixels
by move fifteen and 9,040 by move twenty-one. The first bound forces
thirteen drift ticks, leaving too little budget for the second. -/
theorem noReset (target : FreezeSearch.Target x a b) (r : Recovery.Trace x b 21 v f)
    (lo : 4 ≤ j) (hi : j ≤ 9) : 256 ≤ v j := by
  apply Int.le_of_not_gt
  intro slow
  have shifted : Recovery.Trace x (b+j) (21-j) (fun i ↦ v (j+i)) (fun i ↦ f (j+i)) := by
    refine ⟨by simpa using (show v j ≤ 255 by omega),fun i hi ↦ r.step (j+i) (by omega),?_⟩
    intro i time
    rw [Nat.add_assoc b j i]
    exact r.move (j+i) (by omega)
  have pre := charge (recovery_window r (k := j-1) (by omega) (by omega))
  have reset := r.move (j-1) (by omega)
  rw [Nat.add_assoc b (j-1) 1,show j-1+1 = j by omega] at reset
  have lead := charge (recovery_window shifted (k := 15-j) (by omega) (by omega))
  have total := charge (recovery_window shifted (k := 21-j) (by omega) (by omega))
  rw [show b+j+(15-j) = b+15 by omega] at lead
  rw [show b+j+(21-j) = b+21 by omega] at total
  have bounds : ∀ q : Fin 10, 4 ≤ q.val →
      7552 ≤ deficit Recovery.limit (q.val-1) + 640 + deficit Recovery.limit (15-q.val) ∧
      9040 ≤ deficit Recovery.limit (q.val-1) + 640 + deficit Recovery.limit (21-q.val) :=
    by decide +kernel
  have costs := bounds ⟨j,by omega⟩ lo
  dsimp only at costs
  obtain ⟨hit,pushes,_,_,_,_,rise,budget,_⟩ := target
  unfold lost at pre lead total budget
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.noReset
