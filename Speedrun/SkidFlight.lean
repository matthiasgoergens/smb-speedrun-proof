import Speedrun.SkidCPU
import Speedrun.SkidDrift

namespace Speedrun.Warps.Skid
open Selector Offsets

def Calls (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int)
    (f : Nat → Nat) (air : Nat → Bool) (len : Nat) :=
  ∀ i < len, Call rom i (x (b+i)) (x (b+i+1)) (v i) (v (i+1)) (f i) (f (i+1)) (air i)

private def ramp6 (j : Nat) : Int :=
  416*min (j : Int) 16 - 41 + 456*max 0 ((j : Int)-16)

private def limit6 (right : Bool) (i : Nat) : Int :=
  let j := i+1
  if j ≤ 5 then 335 + 416*(j : Int)
  else if j = 6 ∧ right then 2643
  else if j = 9 ∧ right then 3555
  else ramp6 j

private theorem tail6 (r : Recovery.Trace x b 21 v f)
    (seven : v 7 ≤ 2871) (away : f 7 ≠ 1 → v 7 ≤ 2831) :
    ∀ j, 7 ≤ j → j ≤ 21 → v j ≤ ramp6 j ∧
      (j ≤ 16 → f j ≠ 1 → v j ≤ ramp6 j - 40) := by
  intro j lo
  induction lo with
  | refl => exact fun _ ↦ ⟨seven,fun _ ↦ away⟩
  | @step i hi ih =>
    intro endpt
    obtain ⟨upper,other⟩ := ih (by omega)
    have step := r.step i (by omega)
    have := step.gain
    have := step.turn
    have := step.right
    change 7 ≤ i at hi
    clear ih
    rw [Nat.succ_eq_add_one]
    unfold ramp6 at *
    simp only [Int.natCast_add, Int.natCast_one] at *
    by_cases early : i < 16
    · rw [Int.min_eq_left (by omega),Int.max_eq_left (by omega)] at upper other
      rw [Int.min_eq_left (by omega),Int.max_eq_left (by omega)]
      omega
    · rw [Int.min_eq_right (by omega),Int.max_eq_right (by omega)] at upper
      rw [Int.min_eq_right (by omega),Int.max_eq_right (by omega)]
      omega

/-- A slow sixth move and a moderately fast right-facing sixth move
both fall short. The latter can buy one byte on move six but must
give one back by move nine. -/
theorem sixthPrice (r : Recovery.Trace x b 21 v f)
    (turn : 256 ≤ v 6 → v 6 < 2816 → f 6 = 1 → f 7 ≠ 1 → v 7 ≤ 255)
    (slow : v 6 ≤ 2415 ∨ (v 6 ≤ 2643 ∧ f 6 = 1)) :
    x (b+15) - x b ≤ 3072 ∧ lost x b + 7520 ≤ lost x (b+21) := by
  have seven : v 7 ≤ 2871 ∧ (f 7 ≠ 1 → v 7 ≤ 2831) := by
    have := (r.step 6 (by decide)).gain
    have := (r.step 6 (by decide)).right
    have := (r.step 6 (by decide)).turn
    simp only [Nat.reduceAdd] at *
    omega
  have nine (fast : 2415 < v 6) : v 9 ≤ 3555 := by
    have := (r.step 7 (by decide)).gain
    have := (r.step 7 (by decide)).right
    have := (r.step 8 (by decide)).gain
    simp only [Nat.reduceAdd] at *
    omega
  let limit := limit6 (decide (2415 < v 6))
  have win (k : Nat) (len : k ≤ 21) : Window x b k limit := by
    intro i time
    have speed : v (i+1) ≤ limit i := by
      simp only [limit,limit6,decide_eq_true_eq]
      split
      · exact (r.early (by omega) (by omega)).1
      split
      · rename_i h
        rw [h.1]
        omega
      split
      · rename_i h
        rw [h.1]
        exact nine h.2
      by_cases six : i+1 = 6
      · rw [six]
        change v 6 ≤ 2455
        omega
      exact (tail6 r seven.1 seven.2 (i+1) (by omega) (by omega)).1
    have all : ∀ d : Bool, ∀ j : Fin 21, 0 ≤ limit6 d j.val ∧
        limit6 d j.val < 10496 := by decide +kernel
    have bound : 0 ≤ limit i ∧ limit i < 10496 := all _ ⟨i,by omega⟩
    have := r.move i (by omega)
    omega
  have lead := charge (win 15 (by decide))
  have cost := charge (win 21 (by decide))
  have all : ∀ d : Bool, deficit (limit6 d) 15 = 6528 ∧ deficit (limit6 d) 21 = 7520 :=
    by decide +kernel
  have h : deficit limit 15 = 6528 ∧ deficit limit 21 = 7520 := all _
  unfold lost at *
  omega

/-- Either the camera needs more than twelve pixels of recovery
travel or the release leaves less than 7440 subpixels of loss. -/
def Urgent (x : Nat → Int) (a b : Nat) :=
  x b + 3072 < 256*(x (a+1)/256 + 21) ∨ 14176 < lost x b

theorem urgent_of_slip (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (drift : 1024 ≤ slip x a b) : Urgent x a b := by
  have pre := candidate.2.2.1 s opening
  have hit := candidate.1.1
  unfold slip at drift
  unfold Urgent lost at *
  omega

theorem Urgent.excludes (urgent : Urgent x a b) (candidate : FourTwo.Contender x a b)
    (lead : x (b+15) - x b ≤ 3072) (loss : lost x b + 7440 ≤ lost x (b+21)) : False := by
  have post := candidate.2.1
  obtain ⟨_,_,_,_,_,_,rise,_⟩ := candidate.1
  unfold Urgent at urgent
  omega

def FlightFive (v : Nat → Int) (f : Nat → Nat) (air : Nat → Bool) :=
  (2643 < v 6 ∨ (2415 < v 6 ∧ f 6 ≠ 1)) ∧
  512 ≤ v 1 ∧
  ∀ i < 5, air i = true ∧ f (i+1) ≠ 1 ∧
    416*(i : Int)+336 ≤ v (i+1) ∧ v (i+1) ≤ 416*(i : Int)+711

/-- Only calls after the initial acceleration are needed here.
The call index may start partway through another recovery. -/
theorem flightCore {k : Nat} {air : Nat → Bool} (code : MotionCode rom) (r : Recovery.Trace x b 21 v f)
    (calls : ∀ i, 1 ≤ i → i < 7 →
      Call rom (k+i) (x (b+i)) (x (b+i+1)) (v i) (v (i+1)) (f i) (f (i+1)) (air i))
    (sixth : 2643 < v 6 ∨ (2415 < v 6 ∧ f 6 ≠ 1)) :
    ∀ i < 5, (1 ≤ i → air i = true) ∧ f (i+1) ≠ 1 ∧
      416*(i : Int)+336 ≤ v (i+1) ∧ v (i+1) ≤ 416*(i : Int)+711 := by
  have five : 2000 ≤ v 5 ∧ f 5 ≠ 1 := by
    have := (r.early (i := 5) (by decide) (by decide)).1
    have := (r.step 5 (by decide)).gain
    have := (r.step 5 (by decide)).turn
    have := (r.step 5 (by decide)).right
    have := (Call.details code (calls 5 (by omega) (by decide))).1
    simp only [Nat.reduceAdd] at *
    omega
  have back (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 5) :
      416*(i : Int)-80 ≤ v i ∧ f i ≠ 1 := by
    suffices h : ∀ k j : Nat, k+j = 5 → 1 ≤ j → 416*(j : Int)-80 ≤ v j ∧ f j ≠ 1 from
      h (5-i) i (by omega) lo
    intro k
    induction k with
    | zero =>
      intro j eq _
      rw [show j = 5 by omega]
      exact five
    | succ k ih =>
      intro j eq pos
      have later := ih (j+1) (by omega) (by omega)
      have := (r.early (i := j) (by omega) (by omega)).1
      have := (r.step j (by omega)).gain
      have := (r.step j (by omega)).turn
      have := (Call.details code (calls j (by omega) (by omega))).1
      omega
  intro i time
  have next := back (i+1) (by omega) (by omega)
  have upper := r.early (i := i+1) (by omega) (by omega)
  refine ⟨?_,next.2,by omega,by omega⟩
  intro positive
  cases e : air i with
  | true => rfl
  | false =>
    have data := (Call.bounds code (calls i (by omega) (by omega))).2.2
    have := back i (by omega) (by omega)
    have := r.early (i := i) (by omega) (by omega)
    have := data.2 (.inl e) (by omega) (by omega) next.2
    omega

/-- An urgent release forces five consecutive airborne calls,
even when all subsequent moves have the relaxed acceleration bounds. -/
theorem flightFive (code : MotionCode rom) (r : Recovery.Trace x b 21 v f)
    (calls : Calls rom x b v f air 7) (start : 0 ≤ v 0)
    (candidate : FourTwo.Contender x a b) (urgent : Urgent x a b) : FlightFive v f air := by
  have sixth : 2643 < v 6 ∨ (2415 < v 6 ∧ f 6 ≠ 1) := by
    apply Classical.byContradiction
    intro bad
    obtain ⟨gain,loss⟩ := sixthPrice r (Call.details code (calls 6 (by decide))).1 (by omega)
    exact urgent.excludes candidate gain (by omega)
  have first : 512 ≤ v 1 := by
    apply Int.le_of_not_gt
    intro slow
    obtain ⟨gain,loss⟩ := slowRelease r (by omega) (by omega)
    exact urgent.excludes candidate gain loss
  have core := flightCore (k := 0) (air := air) code r
    (fun i _ hi ↦ by rw [Nat.zero_add]; exact calls i hi) sixth
  refine ⟨sixth,first,?_⟩
  intro i hi
  obtain ⟨fly,rest⟩ := core i hi
  refine ⟨?_,rest⟩
  by_cases zero : i = 0
  · subst i
    cases e : air 0 with
    | true => rfl
    | false =>
      have : v 1 ≤ 456 := (Call.bounds code (calls 0 (by decide))).2.2.1 (.inl e) rfl start r.start
      omega
  exact fly (by omega)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.flightFive
#print axioms Speedrun.Warps.Skid.sixthPrice
