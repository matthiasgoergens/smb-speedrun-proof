import Speedrun.FourTwo

namespace Speedrun.Warps.Skid
open Offsets

/-- At move three the stronger opening budget suffices. For later
moves even the original budget rules out a reset. -/
theorem noResetFrom (target : FreezeSearch.Target x a b) (r : Recovery.Trace x b 21 v f)
    (lo : 3 ≤ j) (hi : j ≤ 9)
    (third : j = 3 → lost x (b+21) ≤ lost x a + 13440) : 256 ≤ v j := by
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
  have bounds : ∀ q : Fin 10, 3 ≤ q.val →
      (q.val = 3 ∧
       7328 ≤ deficit Recovery.limit (q.val-1) + 640 + deficit Recovery.limit (15-q.val) ∧
       8640 ≤ deficit Recovery.limit (q.val-1) + 640 + deficit Recovery.limit (21-q.val)) ∨
      7552 ≤ deficit Recovery.limit (q.val-1) + 640 + deficit Recovery.limit (15-q.val) ∧
      9040 ≤ deficit Recovery.limit (q.val-1) + 640 + deficit Recovery.limit (21-q.val) :=
    by decide +kernel
  have costs := bounds ⟨j,by omega⟩ lo
  dsimp only at costs
  obtain ⟨hit,pushes,_,_,_,_,rise,budget,_⟩ := target
  unfold lost at pre lead total budget third
  omega

/-- A reset on moves four through nine costs at least 7,552 subpixels
by move fifteen and 9,040 by move twenty-one. The first bound forces
thirteen drift ticks, leaving too little budget for the second. -/
theorem noReset (target : FreezeSearch.Target x a b) (r : Recovery.Trace x b 21 v f)
    (lo : 4 ≤ j) (hi : j ≤ 9) : 256 ≤ v j := by
  exact noResetFrom target r (by omega) hi (by omega)

/-- The full opening removes the two longest drifts and requires
a positive speed byte by the third recovery move. -/
theorem shortlist (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s) :
    b-a-1 ≤ 15 ∧ 640*((b-a-1 : Nat) : Int) ≤ x b - x (a+1) + 6080 ∧
      ∀ v f, Recovery.Trace x b 21 v f → ∀ i, 3 ≤ i → i ≤ 9 → 256 ≤ v i := by
  obtain ⟨target,cost⟩ := candidate
  have budget := cost s opening
  have positive := fun v f (r : Recovery.Trace x b 21 v f) i lo hi ↦
    noResetFrom target r (j := i) lo hi (fun _ ↦ budget)
  obtain ⟨hit,pushes,duration,_,_,_,_,_,v,f,r,_⟩ := target
  have h := charge (recovery_window r (k := 21) (by decide) (by decide))
  rw [show deficit Recovery.limit 21 = 7104 by decide +kernel] at h
  unfold lost at h budget
  exact ⟨by omega,by omega,positive⟩

def eight (i : Nat) := freeSpeed 9 (i+1)

/-- With eight skid restrictions the 21 moves already charged in
the episode suffice. No space for a longer recovery is required. -/
theorem eightPrice (r : Recovery.Trace x b 21 v f)
    (target : FreezeSearch.Target x a b) (nine : ∀ i ≤ 9, v i ≤ low i) :
    lost x a + 13600 ≤ lost x (b+21) := by
  have win (k : Nat) (len : k ≤ 21) : Window x b k eight := by
    intro i time
    have := (highAfter r nine (.inl rfl) (i := i+1) (by omega)).1
    have := r.move i (by omega)
    have all : ∀ j : Fin 21, 0 ≤ eight j.val ∧ eight j.val < 10496 := by decide +kernel
    have bound : 0 ≤ eight i ∧ eight i < 10496 := all ⟨i,by omega⟩
    unfold eight at bound ⊢
    omega
  have h := charge (win 15 (by decide))
  have g := charge (win 21 (by decide))
  rw [show deficit eight 15 = 7312 by decide +kernel] at h
  rw [show deficit eight 21 = 8736 by decide +kernel] at g
  obtain ⟨hit,pushes,_,_,_,_,rise,_⟩ := target
  unfold lost at *
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.noReset
#print axioms Speedrun.Warps.Skid.shortlist
#print axioms Speedrun.Warps.Skid.eightPrice
