import Speedrun.PadMotion
import Speedrun.RecoveryTail

namespace Speedrun.Warps.Skid.PadMotion
open Offsets

/-- Necessary packed velocities on entry to recovery moves 15–20.
Below any one of these thresholds, even a gain of 456 on every
remaining move cannot keep the loss below 7520 subpixels. -/
def threshold (j : Nat) : Int :=
  match j with
  | 14 => 5344
  | 15 => 5656
  | 16 => 5944
  | 17 => 6200
  | 19 => 5344
  | _ => 6312

private def stalled (j i : Nat) :=
  if i+1 < j then Recovery.limit i
  else min (Recovery.limit i) (threshold j - 1 + 456*((i:Int)+1-j))

private theorem costs : ∀ j : Fin 20, 14 ≤ j.val →
    7520 ≤ deficit (stalled j.val) 21 ∧ 256 ≤ threshold j.val := by decide +kernel

theorem extendedBand (r : Recovery.Trace x b 21 v f)
    (cheap : lost x (b+21) < lost x b + 7520)
    (j : Nat) (lo : 14 ≤ j) (hi : j < 20) : threshold j ≤ v j := by
  apply Int.le_of_not_gt
  intro small
  have bounds : 7520 ≤ deficit (stalled j) 21 ∧ 256 ≤ threshold j := costs ⟨j,hi⟩ lo
  have speed (i : Nat) (start : j ≤ i) (endpt : i ≤ 21) :
      v i ≤ threshold j - 1 + 456*((i:Int)-j) := by
    induction start with
    | refl => omega
    | @step i h ih =>
      change j ≤ i at h
      have := ih (by omega)
      have := (r.step i (by omega)).gain
      rw [Nat.succ_eq_add_one]
      omega
  have win : Window x b 21 (stalled j) := by
    intro i time
    have := recovery_window r (by decide : 21 ≤ 21) (by decide) i time
    unfold stalled
    split
    · assumption
    have := speed (i+1) (by omega) time
    have := r.move i time
    omega
  have := charge win
  omega

theorem band (r : Recovery.Trace x b 21 v f)
    (cheap : lost x (b+21) < lost x b + 7520)
    (j : Nat) (lo : 14 ≤ j) (hi : j < 19) : threshold j ≤ v j :=
  extendedBand r cheap j lo (by omega)

/-- A skipped horizontal update or any other non-advancing move
inside the observation window already costs the whole allowance. -/
theorem progress (r : Recovery.Trace x b 21 v f)
    (cheap : lost x (b+21) < lost x b + 7520)
    (j : Nat) (lo : 14 ≤ j) (hi : j < 19) : x (b+j) < x (b+j+1) := by
  apply Int.lt_of_not_ge
  intro stopped
  let lim := fun i ↦ if 15+i = j then (0:Int) else Recovery.limit (15+i)
  have tail : Window x (b+15) 6 lim := by
    intro i h
    rw [Nat.add_assoc b 15 i]
    unfold lim
    split
    · rename_i eq
      rw [eq]
      omega
    exact recovery_window r (k := 21) (by decide) (by decide) (15+i) (by omega)
  have cost := charge tail
  rw [show b+15+6=b+21 by omega] at cost
  by_cases first : j = 14
  · subst j
    have pre := (pairedPrefix r (by decide)).1
    have step : x (b+14)-x (b+13) ≤ 384 := recovery_window r
      (k := 21) (by decide) (by decide) 13 (by decide)
    rw [show deficit lim 6 = 816 by decide] at cost
    rw [show b+14+1=b+15 by omega] at stopped
    unfold lost at *
    omega
  have table : ∀ k : Fin 19, 15 ≤ k.val →
      1200 ≤ deficit (fun i ↦ if 15+i = k.val then 0 else Recovery.limit (15+i)) 6 := by decide
  have bound : 1200 ≤ deficit lim 6 := table ⟨j,hi⟩ (by change 15 ≤ j; omega)
  have := (pairedRecovery r).1
  unfold lost at *
  omega

/-- An observation is needed only at substantial positive speed.
In particular no freshness condition is imposed on speed byte zero. -/
def Samples (rom : Selector.ROM) (x : Nat → Int) (b : Nat)
    (v : Nat → Int) (f : Nat → Nat) (endpt : Nat) :=
  ∀ j, j < endpt → (j = crossingIndex v f ∨ (16 ≤ j ∧ f 16 = 1)) →
    threshold j ≤ v j → x (b+j) < x (b+j+1) →
    Observed rom (x (b+j)) (x (b+j+1)) (v j) (v (j+1)) (f j) (f (j+1))

theorem Samples.ofBand (code : Code rom)
    (fast : ∀ j, 14 ≤ j → j < 19 → threshold j ≤ v j)
    (moving : ∀ j, 14 ≤ j → j < 19 → x (b+j) < x (b+j+1))
    (obs : Samples rom x b v f k) (hi : k ≤ 19) :
    ∃ air, SelectedCalls rom x b v f air k := by
  have one (j : Nat) : ∃ air, j < k → (j = crossingIndex v f ∨ (16 ≤ j ∧ f 16 = 1)) →
      Call rom j (x (b+j)) (x (b+j+1)) (v j) (v (j+1)) (f j) (f (j+1)) air := by
    by_cases take : j < k ∧ (j = crossingIndex v f ∨ (16 ≤ j ∧ f 16 = 1))
    · have lo : 14 ≤ j := by unfold crossingIndex at take; split at take <;> omega
      obtain ⟨air,h⟩ := (obs j take.1 take.2
        (fast j lo (by omega)) (moving j lo (by omega))).call code (i := j) (by omega)
      exact ⟨air,fun _ _ ↦ h⟩
    exact ⟨false,by omega⟩
  exact ⟨fun j ↦ Classical.choose (one j),fun j ↦ Classical.choose_spec (one j)⟩

theorem Samples.price (code : Code rom) (motion : Selector.MotionCode rom)
    (r : Recovery.Trace x b 21 v f) (obs : Samples rom x b v f 16) :
    lost x b + 7216 ≤ lost x (b+21) := by
  by_cases cheap : lost x (b+21) < lost x b + 7520
  · obtain ⟨_,calls⟩ := obs.ofBand code (band r cheap) (progress r cheap) (by decide)
    exact sixteenPrice r (calls.sixteen motion r (by decide) (by decide)).1
  omega

#print axioms band
#print axioms Samples.price
end Speedrun.Warps.Skid.PadMotion
