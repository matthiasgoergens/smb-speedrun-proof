import Speedrun.FourTwo

namespace Speedrun.Warps.Skid
open Offsets

/-- At move three the stronger opening budget suffices. For later
moves even the original budget rules out a reset. -/
theorem noResetFrom (target : FreezeSearch.Target x a b) (r : Recovery.Trace x b 21 v f)
    (lo : 3 ≤ j) (hi : j ≤ 14)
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
  have bounds : ∀ q : Fin 15, 3 ≤ q.val →
      (q.val = 3 ∧
       7328 ≤ deficit Recovery.limit (q.val-1) + 640 + deficit Recovery.limit (15-q.val) ∧
       8640 ≤ deficit Recovery.limit (q.val-1) + 640 + deficit Recovery.limit (21-q.val)) ∨
      (7040 ≤ deficit Recovery.limit (q.val-1) + 640 + deficit Recovery.limit (15-q.val) ∧
       10096 ≤ deficit Recovery.limit (q.val-1) + 640 + deficit Recovery.limit (21-q.val)) ∨
      7552 ≤ deficit Recovery.limit (q.val-1) + 640 + deficit Recovery.limit (15-q.val) ∧
      9040 ≤ deficit Recovery.limit (q.val-1) + 640 + deficit Recovery.limit (21-q.val) :=
    by decide +kernel
  have costs := bounds ⟨j,by omega⟩ lo
  dsimp only at costs
  obtain ⟨hit,pushes,_,_,_,_,rise,budget,_⟩ := target
  unfold lost at pre lead total budget third
  omega

/-- A reset through move twelve requires at least thirteen drift
ticks. Even a reset on move thirteen or fourteen needs eleven
drift ticks and costs at least 10,096 in recovery alone. -/
theorem noReset (target : FreezeSearch.Target x a b) (r : Recovery.Trace x b 21 v f)
    (lo : 4 ≤ j) (hi : j ≤ 14) : 256 ≤ v j := by
  exact noResetFrom target r (by omega) hi (by omega)

/-- The full opening removes the two longest drifts and requires
a positive speed byte by the third recovery move. -/
theorem shortlist (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s) :
    b-a-1 ≤ 15 ∧ 640*((b-a-1 : Nat) : Int) ≤ x b - x (a+1) + 6080 ∧
      ∀ v f, Recovery.Trace x b 21 v f → ∀ i, 3 ≤ i → i ≤ 9 → 256 ≤ v i := by
  have target := candidate.1
  have budget := candidate.budget opening
  have positive := fun v f (r : Recovery.Trace x b 21 v f) i lo (hi : i ≤ 9) ↦
    noResetFrom target r (j := i) lo (by omega) (fun _ ↦ budget)
  obtain ⟨hit,pushes,duration,_,_,_,_,_,v,f,r,_⟩ := target
  have h := charge (recovery_window r (k := 21) (by decide) (by decide))
  rw [show deficit Recovery.limit 21 = 7104 by decide +kernel] at h
  unfold lost at h budget
  exact ⟨by omega,by omega,positive⟩

/-- Grant up to 711 and 939 on the first two moves. From the
third move this coincides with the ground skid envelope. -/
def prefixLimit (i : Nat) : Int := if i = 0 then 255 else 483 + 228*i

theorem low_le_prefixLimit (i : Nat) : low i ≤ prefixLimit i := by
  unfold low prefixLimit
  repeat' split <;> omega

def eight (i : Nat) := if i < 2 then prefixLimit (i+1) else freeSpeed 9 (i+1)

/-- With eight skid restrictions the 21 moves already charged in
the episode suffice. No space for a longer recovery is required. -/
theorem eightPrice (r : Recovery.Trace x b 21 v f)
    (target : FreezeSearch.Target x a b) (nine : ∀ i ≤ 9, v i ≤ prefixLimit i) :
    lost x a + 13584 ≤ lost x (b+21) := by
  have win (k : Nat) (len : k ≤ 21) : Window x b k eight := by
    intro i time
    have speed : v (i+1) ≤ eight i := by
      unfold eight
      split
      · exact nine _ (by omega)
      · apply (highAfterFrom r (last := 9) _ (.inl rfl) (by omega) (by omega)).1
        intro j hj lo
        have := nine j hj
        unfold prefixLimit at this
        unfold low
        repeat' split <;> omega
    have := r.move i (by omega)
    have all : ∀ j : Fin 21, 0 ≤ eight j.val ∧ eight j.val < 10496 := by decide +kernel
    have bound : 0 ≤ eight i ∧ eight i < 10496 := all ⟨i,by omega⟩
    omega
  have h := charge (win 15 (by decide))
  have g := charge (win 21 (by decide))
  rw [show deficit eight 15 = 7296 by decide +kernel] at h
  rw [show deficit eight 21 = 8720 by decide +kernel] at g
  obtain ⟨hit,pushes,_,_,_,_,rise,_⟩ := target
  unfold lost at *
  omega

/-- A fourth speed at most 711 is reachable in one relaxed step
from 255. Restart the general recovery envelope three moves in. -/
theorem fourPrice (r : Recovery.Trace x b 21 v f)
    (target : FreezeSearch.Target x a b) (prefixBound : ∀ i ≤ 2, v i ≤ prefixLimit i)
    (third : v 3 ≤ 711)
    (slow : v 4 ≤ 711) : lost x a + 13488 ≤ lost x (b+21) := by
  let u := fun i : Nat ↦ if i = 0 then (255 : Int) else v (3+i)
  have shifted : Recovery.Trace x (b+3) 18 u (fun i ↦ f (3+i)) := by
    refine ⟨by simp [u],?_,?_⟩
    · rintro (_|i) hi
      · simp [u]
        constructor <;> intros <;> omega
      · simpa [u,Nat.add_assoc] using r.step (3+(i+1)) (by omega)
    · intro i hi
      simpa [u,Nat.add_assoc] using r.move (3+i) (by omega)
  let cap := fun i : Nat ↦ if i = 1 then (939 : Int) else 711
  have pre : Window x b 3 cap := by
    intro i hi
    have := r.move i (by omega)
    have one : v 1 ≤ 711 := prefixBound 1 (by decide)
    have two : v 2 ≤ 939 := prefixBound 2 (by decide)
    have cases : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases cases with rfl | rfl | rfl <;> simp [cap] at * <;> omega
  have h := charge pre
  have g := charge (recovery_window shifted (k := 12) (by decide) (by decide))
  have t := charge (recovery_window shifted (k := 18) (by decide) (by decide))
  rw [show deficit cap 3 = 1808 by decide +kernel] at h
  rw [show deficit Recovery.limit 12 = 5504 by decide +kernel, Nat.add_assoc, show 3+12 = 15 by rfl] at g
  rw [show deficit Recovery.limit 18 = 6816 by decide +kernel, Nat.add_assoc, show 3+18 = 21 by rfl] at t
  obtain ⟨hit,pushes,_,_,_,_,rise,_⟩ := target
  unfold lost at *
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.noReset
#print axioms Speedrun.Warps.Skid.shortlist
#print axioms Speedrun.Warps.Skid.eightPrice
#print axioms Speedrun.Warps.Skid.fourPrice
