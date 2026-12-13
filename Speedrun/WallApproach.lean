import Speedrun.InterruptedRooms
import Speedrun.BurstBudget

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- After impact the speed byte has been cleared. Until the player
reaches pixel 468, accept ordinary calls, foot corrections
or drift steps where a slow exit makes no forward progress. Index zero of Call has a
direction requirement specific to release, so start at one. -/
def Approach (rom : ROM) (x : Nat → Int) (a : Nat) :=
  ∃ v : Nat → Int, v 0 ≤ 255 ∧
    ∀ i < 6, x (a+1+i) < 468*256 →
      (∃ face next air, Call rom (i+1) (x (a+1+i)) (x (a+1+i+1))
        (v i) (v (i+1)) face next air) ∨ ColumnPush rom (x (a+1+i+1)) ∨
      ((∃ f g, BurstStep (x (a+1+i)) (x (a+1+i+1)) (v i) (v (i+1)) f g) ∧
        (v (i+1) ≤ 255 → x (a+1+i+1) ≤ x (a+1+i)))

private theorem Approach.bounds (movement : MotionCode rom) (wall : ImpedeBlock rom)
    (feet : ClearFeet rom) (approach : Approach rom x a) :
    ∃ v : Nat → Int, v 0 ≤ 255 ∧ ∀ i < 6, x (a+1+i) < 468*256 →
      x (a+1+i+1) - x (a+1+i) ≤ 256 →
      v (i+1) ≤ max (v i) 0 + 456 ∧
      x (a+1+i+1) - x (a+1+i) ≤ max 0 (16*(v (i+1)/256)) := by
  obtain ⟨v,slow,steps⟩ := approach
  refine ⟨v,slow,?_⟩
  intro i hi near cap
  rcases steps i hi near with ⟨_,_,_,call⟩ | push | ⟨⟨_,_,w,step,out,move,_⟩,stop⟩
  · obtain ⟨step,move,_⟩ := call.bounds movement
    exact ⟨step.gain,move⟩
  · have := push.bound wall feet
    omega
  have := step.gain
  omega

private def travel : Nat → Int
  | 0 => 0
  | i+1 => travel i + 16*((255+456*((i : Int)+1))/256)

/-- The probe must be at or beyond 468 before any ordinary forward
foot correction. Until then only acceleration pays for travel. -/
private theorem Approach.before (movement : MotionCode rom) (wall : ImpedeBlock rom)
    (feet : ClearFeet rom) (approach : Approach rom x a)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (time : a+1+6 ≤ b) (len : j ≤ 6)
    (near : ∀ i < j, x (a+1) + travel i < 468*256) :
    x (a+1+j) ≤ x (a+1) + travel j := by
  obtain ⟨v,slow,steps⟩ := approach.bounds movement wall feet
  have progress (i : Nat) (hi : i ≤ j) :
      x (a+1+i) ≤ x (a+1) + travel i ∧ v i ≤ 255+456*(i : Int) := by
    induction i with
    | zero => simp [travel,slow]
    | succ i ih =>
      obtain ⟨pos,speed⟩ := ih (by omega)
      have := near i hi
      rw [← Nat.add_assoc,travel]
      obtain ⟨gain,move⟩ := steps i (by omega) (by omega) (cap _ (by omega) (by omega))
      omega
  exact (progress j (by omega)).1

theorem Approach.first (movement : MotionCode rom) (wall : ImpedeBlock rom)
    (feet : ClearFeet rom) (approach : Approach rom x a)
    (near : x (a+1) < 468*256) (cap : x (a+1+1) - x (a+1) ≤ 256) :
    x (a+1+1) - x (a+1) ≤ 32 := by
  obtain ⟨v,slow,steps⟩ := approach.bounds movement wall feet
  obtain ⟨gain,move⟩ := steps 0 (by decide) near cap
  simp only [Nat.add_zero] at *
  omega

/-- Two ordinary moves reach at most 96 subpixels after a reset.
The second call is still before the correction column if the first
cannot reach pixel 468. -/
theorem Approach.two (movement : MotionCode rom) (wall : ImpedeBlock rom)
    (feet : ClearFeet rom) (approach : Approach rom x a)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (time : a+1+6 ≤ b) (near : x (a+1)+32 < 468*256) :
    x (a+3) ≤ x (a+1) + 96 := by
  have h := approach.before movement wall feet cap time (j := 2) (by decide)
    (fun i hi ↦ by
      have : travel i ≤ 32 := (by decide : ∀ z : Fin 2, travel z.val ≤ 32) ⟨i,hi⟩
      omega)
  rw [show travel 2 = 96 by decide] at h
  exact h

theorem Approach.loss (movement : MotionCode rom) (wall : ImpedeBlock rom)
    (feet : ClearFeet rom) (approach : Approach rom x a)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (time : a+1+6 ≤ b) :
    (x (a+1) < 468*256 → 224 ≤ slip x a b) ∧
    (x (a+1) < 467*256+64 → 704 ≤ slip x a b) ∧
    (x (a+1) < 466*256+48 → 896 ≤ slip x a b) := by
  have cost (j : Nat) (len : j ≤ 6)
      (near : ∀ i < j, x (a+1) + travel i < 468*256) :
      256*(j : Int) - travel j ≤ slip x a b := by
    have start := approach.before movement wall feet cap time len near
    have tail (t : Nat) (lo : a+1+j ≤ t) (hi : t ≤ b) :
        x t ≤ x (a+1+j) + 256*((t : Int)-a-1-j) := by
      induction lo with
      | refl => omega
      | @step i lo ih =>
        change a+1+j ≤ i at lo
        have := ih (by omega)
        have := cap i (by omega) hi
        rw [Nat.succ_eq_add_one]
        omega
    have := tail b (by omega) (by omega)
    unfold slip
    omega
  refine ⟨fun h ↦ cost 1 (by decide) ?_,fun h ↦ cost 4 (by decide) ?_,
    fun h ↦ cost 6 (by decide) ?_⟩
  · intro i hi
    rw [show i = 0 by omega,travel]
    omega
  · intro i hi
    have : travel i ≤ 192 := (by decide : ∀ z : Fin 4, travel z.val ≤ 192) ⟨i,hi⟩
    omega
  · intro i hi
    have : travel i ≤ 464 := (by decide : ∀ z : Fin 6, travel z.val ≤ 464) ⟨i,hi⟩
    omega

/-- At three thresholds, the missing travel forces
a longer drift and consumes another tick of the pipe budget. -/
theorem Approach.deadlines (movement : MotionCode rom) (wall : ImpedeBlock rom)
    (feet : ClearFeet rom) (approach : Approach rom x a)
    (drift : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (room : FreezeSearch.Room x n count) (candidate : FourTwo.Contender x a b)
    (budget : PipeBudget x a b n)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256) :
    let h := x n/256 - 1348
    let k := (b : Int)-a-1
    (x (a+1) < 468*256 → 9+h ≤ k ∧ 573+h ≤ n) ∧
    (x (a+1) < 467*256+64 → 10+h ≤ k ∧ 574+h ≤ n) ∧
    (x (a+1) < 466*256+48 → 11+h ≤ k ∧ 575+h ≤ n) := by
  obtain ⟨_,_,duration,_,_,_,_,_,v,f,trace,_⟩ := candidate.1
  have gain := (pairedRecovery trace).1
  have pipe := room.pipe
  obtain ⟨one,two,three⟩ := approach.loss movement wall feet drift (by omega)
  unfold PipeBudget at budget
  unfold slip at one two three budget
  dsimp only
  refine ⟨fun h ↦ ?_,fun h ↦ ?_,fun h ↦ ?_⟩
  · have := one h
    omega
  · have := two h
    omega
  · have := three h
    omega

/-- The opening leaves at most 467 pixels and 16 subpixels after
an impact at update 200. This forces four ordinary movement calls. -/
theorem Approach.early (movement : MotionCode rom) (wall : ImpedeBlock rom)
    (feet : ClearFeet rom) (approach : Approach rom x a)
    (drift : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (room : FreezeSearch.Room x n count) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (budget : PipeBudget x a b n)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (early : a ≤ 199) :
    10 + (x n/256 - 1348) ≤ (b : Int)-a-1 ∧ 574 + (x n/256 - 1348) ≤ n := by
  have first := candidate.2.2.1 s opening
  have hit := candidate.1.1
  unfold lost at first
  exact (approach.deadlines movement wall feet drift room candidate budget camera).2.1 (by omega)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.Approach.early
#print axioms Speedrun.Warps.Skid.Approach.deadlines
#print axioms Speedrun.Warps.Skid.Approach.loss
