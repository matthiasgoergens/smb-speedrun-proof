import Speedrun.DriftDeadline

namespace Speedrun.Warps.Skid
open Selector Offsets

private theorem slowerTail (r : Recovery.Trace x b 24 v f)
    (slow : v 16 ≤ 6399) (cap : v 18 ≤ 7083) :
    lost x (b+15) + 1312 ≤ lost x (b+24) := by
  have upper (i : Nat) (hi : i < 7) : v (18+i) ≤ 7083 + 456*(i : Int) := by
    induction i with
    | zero => simpa using cap
    | succ i ih =>
      have := ih (by omega)
      have := (r.step (18+i) (by omega)).gain
      rw [← Nat.add_assoc]
      omega
  have win : Window x (b+17) 7 (fun i ↦ 7083 + 456*(i : Int)) := by
    intro i hi
    have := upper i hi
    have h := r.move (17+i) (by omega)
    rw [show 17+i+1 = 18+i by omega] at h
    rw [Nat.add_assoc b 17 i]
    dsimp only
    omega
  have loss := charge win
  rw [show deficit (fun i ↦ 7083 + 456*(i : Int)) 7 = 832 by decide,
    show b+17+7 = b+24 by omega] at loss
  have v17 := (r.step 16 (by decide)).gain
  have h16 := r.move 15 (by decide)
  have h17 := r.move 16 (by decide)
  simp only [Nat.add_assoc,Nat.reduceAdd] at *
  unfold lost at *
  omega

/-- With at most sixteen spare subpixels, the first crossing of
speed byte 25 must be on move fifteen and the turn back on sixteen. -/
theorem fastTurn (code : MotionCode rom) (r : Recovery.Trace x b 24 v f)
    (calls : TailCalls rom x b v f air)
    (cheap : lost x (b+24) ≤ lost x b + 7536) :
    6552 ≤ v 15 ∧ f 15 = 1 ∧ 6400 ≤ v 16 ∧ f 16 ≠ 1 ∧
    3264 ≤ x (b+15) - x b := by
  have trace : Recovery.Trace x b 21 v f :=
    ⟨r.start,fun i hi ↦ r.step i (by omega),fun i hi ↦ r.move i (by omega)⟩
  have lead := (pairedRecovery trace).1
  have late := tailLoss code r calls
  have away : f 16 ≠ 1 := by unfold lost at *; omega
  have high : 6400 ≤ v 16 := by
    apply Int.le_of_not_gt
    intro slow
    have upper : v 18 ≤ 7083 := by
      have := (r.step 16 (by decide)).gain
      have := (r.step 17 (by decide)).gain
      have := calls.step code r 16 (by decide) (by decide)
      have := calls.step code r 17 (by decide) (by decide)
      simp only [Nat.reduceAdd] at *
      omega
    have := slowerTail r (by omega) upper
    unfold lost at *
    omega
  have := calls.step code r 14 (by decide) (by decide)
  have := calls.step code r 15 (by decide) (by decide)
  have bound : v 14 ≤ 6159 := (r.early (i := 14) (by decide) (by decide)).1
  simp only [Nat.reduceAdd] at *
  unfold lost at *
  omega

private theorem beforeTurn (r : Recovery.Trace x b 24 v f) (high : 6552 ≤ v 15)
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 14) :
    272 + 416*(i : Int) ≤ v i ∧ f i ≠ 1 := by
  have prev (j : Nat) (start : 1 ≤ j) (time : j ≤ 14) (next : 272 + 416*((j : Int)+1) ≤ v (j+1))
      (dir : f (j+1) ≠ 1 ∨ 6552 ≤ v (j+1)) :
      272 + 416*(j : Int) ≤ v j ∧ f j ≠ 1 := by
    have := (r.early (i := j) (by omega) (by omega)).1
    have h := r.step j (by omega)
    have := h.gain
    have := h.turn
    have := h.right
    omega
  have back (j : Nat) (time : j ≤ 13) :
      272 + 416*((14-j : Nat) : Int) ≤ v (14-j) ∧ f (14-j) ≠ 1 := by
    induction j with
    | zero => exact prev 14 (by decide) (by decide) (by simp; omega) (.inr high)
    | succ j ih =>
      have h := ih (by omega)
      rw [show 14-j = 14-(j+1)+1 by omega] at h
      exact prev _ (by omega) (by omega) (by omega) (.inl h.2)
  simpa [show 14-(14-i) = i by omega] using back (14-i) (by omega)

private def slowLimit (i : Nat) : Int :=
  703 + 416*(i : Int) + if i = 14 then 40 else 0

/-- A first speed below 704 misses a speed byte on both move
three and move eleven. At most one such loss is affordable. -/
theorem fastForce (code : MotionCode rom) (r : Recovery.Trace x b 24 v f)
    (calls : TailCalls rom x b v f air)
    (cheap : lost x (b+24) ≤ lost x b + 7536) :
    704 ≤ v 1 ∧ 248 ≤ v 0 ∧ (∀ i, 1 ≤ i → i ≤ 14 → f i ≠ 1) := by
  obtain ⟨high,_,_,_,lead⟩ := fastTurn code r calls cheap
  have bound := beforeTurn r high
  have first : 704 ≤ v 1 := by
    apply Int.le_of_not_gt
    intro slow
    have speed (i : Nat) (hi : i < 15) : v (i+1) ≤ slowLimit i := by
      induction i with
      | zero => rw [show slowLimit 0 = 703 by decide]; exact Int.le_of_lt_add_one slow
      | succ i ih =>
        have prev := ih (by omega)
        have lo := (bound (i+1) (by omega) (by omega)).1
        have step := r.step (i+1) (by omega)
        have := step.gain
        have := step.turn
        have away (early : i+1 < 14) := (bound (i+1+1) (by omega) (by omega)).2
        unfold slowLimit at *
        split <;> omega
    have win : Window x b 15 slowLimit := by
      intro i time
      have := speed i time
      have := r.move i (by omega)
      unfold slowLimit at *
      omega
    have cost := charge win
    rw [show deficit slowLimit 15 = 6352 by decide] at cost
    unfold lost at cost
    omega
  have gain : v 1 ≤ max (v 0) 0 + 456 := (r.step 0 (by decide)).gain
  exact ⟨first,by omega,fun i lo hi ↦ (bound i lo hi).2⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.fastTurn
#print axioms Speedrun.Warps.Skid.fastForce
