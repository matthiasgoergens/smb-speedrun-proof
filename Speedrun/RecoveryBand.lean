import Speedrun.PadMotion
import Speedrun.RecoveryTail

namespace Speedrun.Warps.Skid.PadMotion
open Offsets

/-- Necessary packed velocities on entry to recovery moves 15–19.
Below any one of these thresholds, even a gain of 456 on every
remaining move cannot keep the loss below 7520 subpixels. -/
def threshold (j : Nat) : Int :=
  match j with
  | 14 => 5344
  | 15 => 5656
  | 16 => 5944
  | 17 => 6200
  | _ => 6312

private def stalled (j i : Nat) :=
  if i+1 < j then Recovery.limit i
  else min (Recovery.limit i) (threshold j - 1 + 456*((i:Int)+1-j))

private theorem costs : ∀ j : Fin 19, 14 ≤ j.val →
    7520 ≤ deficit (stalled j.val) 21 ∧ 256 ≤ threshold j.val := by decide +kernel

theorem band (r : Recovery.Trace x b 21 v f)
    (cheap : lost x (b+21) < lost x b + 7520)
    (j : Nat) (lo : 14 ≤ j) (hi : j < 19) : threshold j ≤ v j := by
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

/-- An observation is needed only at substantial positive speed.
In particular no freshness condition is imposed on speed byte zero. -/
def Samples (rom : Selector.ROM) (x : Nat → Int) (b : Nat)
    (v : Nat → Int) (f : Nat → Nat) (endpt : Nat) :=
  ∀ j, 14 ≤ j → j < endpt → threshold j ≤ v j →
    Observed rom (x (b+j)) (x (b+j+1)) (v j) (v (j+1)) (f j) (f (j+1))

theorem Samples.calls (code : Code rom) (r : Recovery.Trace x b 21 v f)
    (cheap : lost x (b+21) < lost x b + 7520)
    (obs : Samples rom x b v f k) (hi : k ≤ 19) :
    ∃ air : Nat → Bool, ∀ j, 14 ≤ j → j < k →
      Call rom j (x (b+j)) (x (b+j+1)) (v j) (v (j+1)) (f j) (f (j+1)) (air j) := by
  have one (j : Nat) : ∃ air, 14 ≤ j → j < k →
      Call rom j (x (b+j)) (x (b+j+1)) (v j) (v (j+1)) (f j) (f (j+1)) air := by
    by_cases take : 14 ≤ j ∧ j < k
    · obtain ⟨air,h⟩ := (obs j take.1 take.2
        (band r cheap j take.1 (by omega))).call code (i := j) (by omega)
      exact ⟨air,fun _ _ ↦ h⟩
    exact ⟨false,by omega⟩
  exact ⟨fun j ↦ Classical.choose (one j),fun j ↦ Classical.choose_spec (one j)⟩

theorem Samples.price (code : Code rom) (motion : Selector.MotionCode rom)
    (r : Recovery.Trace x b 21 v f) (obs : Samples rom x b v f 16) :
    lost x b + 7216 ≤ lost x (b+21) := by
  by_cases cheap : lost x (b+21) < lost x b + 7520
  · obtain ⟨_,calls⟩ := obs.calls code r cheap (by decide)
    exact walkPrice motion r calls
  omega

#print axioms band
#print axioms Samples.price
end Speedrun.Warps.Skid.PadMotion
