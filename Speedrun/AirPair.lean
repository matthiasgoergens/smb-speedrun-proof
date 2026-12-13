import Speedrun.WallSchedule
import Speedrun.SkidJump

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- Two consecutive air movements, both finishing with positive
speed byte and facing away from Right. Index i counts movements
already completed at the start of the second call. -/
def AirPair (v : Nat → Int) (f : Nat → Nat) (air : Nat → Bool) (i : Nat) :=
  air (i-1) = true ∧ air i = true ∧ f i ≠ 1 ∧ f (i+1) ≠ 1 ∧
  295 + 228*(i : Int) < v i ∧ 483 + 228*((i : Int)+1) < v (i+1)

/-- Without two successive fast air calls, every two steps facing
away can gain at most one double acceleration above the envelope.
Facing Right buys one extra double acceleration on the switch. -/
private theorem isolated (code : MotionCode rom) (r : Recovery.Trace x b 24 v f)
    (calls : Calls rom x b v f air 10) (start : 0 ≤ v 0)
    (none : ∀ i, 1 ≤ i → i ≤ 9 → ¬ AirPair v f air i)
    (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 10) :
    v i ≤ 711 + 228*(i : Int) ∧
    (f i ≠ 1 → v i ≤ 483 + 228*(i : Int) ∧
      (air (i-1) = false → v i ≤ 255 + 228*(i : Int))) := by
  induction lo with
  | refl =>
    have := r.start
    have gain : v 1 ≤ max (v 0) 0 + 456 := (r.step 0 (by decide)).gain
    have ground := (Call.bounds code (calls 0 (by decide))).2.2.1
    simp only [Nat.reduceSub,Nat.reduceAdd] at *
    exact ⟨by omega,fun _ ↦ ⟨by omega,fun h ↦ by
      have := ground (.inl h) trivial start (by omega)
      omega⟩⟩
  | @step i lo ih =>
    change 1 ≤ i at lo
    rw [Nat.succ_eq_add_one]
    obtain ⟨upper,away⟩ := ih (by omega)
    have step := r.step i (by omega)
    have gain := step.gain
    have small : v i < 2816 := by omega
    have right := step.right
    have turn := step.turn
    have data := Call.details code (calls i (by omega))
    constructor
    · by_cases face : f i = 1
      · by_cases pos : 256 ≤ v i
        · have := right pos (by omega) face
          omega
        omega
      have := (away face).1
      omega
    intro face
    have ground (h : air i = false) : v (i+1) ≤ 255 + 228*((i : Int)+1) := by
      by_cases pos : 256 ≤ v i
      · rcases data.2.2.2.2 (.inl h) pos small face with stop | ⟨back,coast⟩
        · omega
        have := (away back).1
        omega
      omega
    refine ⟨?_,by simpa using ground⟩
    apply Int.le_of_not_gt
    intro fast
    have pos : 256 ≤ v i := by omega
    have back : f i ≠ 1 := by
      intro prev
      have := data.1 pos small prev face
      omega
    have := turn pos (by omega) face
    apply none i lo (by omega)
    refine ⟨?_,?_,back,face,by omega,by omega⟩
    · cases h : air (i-1) with
      | true => rfl
      | false => have := (away back).2 h; omega
    cases h : air i with
    | true => rfl
    | false => have := ground h; omega

private def pairRamp (i : Nat) : Int :=
  3259 + 416*min 7 ((i : Int)-11) + 456*max 0 ((i : Int)-18)

private def pairEnvelope (i : Nat) : Int :=
  if i = 0 then 711 else if i < 10 then 711 + 228*((i : Int)+1) else pairRamp (i+1)

private theorem tail (r : Recovery.Trace x b 24 v f)
    (ten : v 10 ≤ 2991) (back : f 10 ≠ 1 → v 10 ≤ 2763)
    (j : Nat) (lo : 11 ≤ j) (hi : j ≤ 24) :
    v j ≤ pairRamp j ∧ (j ≤ 18 → f j ≠ 1 → v j ≤ pairRamp j - 40) := by
  induction lo with
  | refl =>
    have g := (r.step 10 (by decide)).gain
    have h := (r.step 10 (by decide)).right
    have t := (r.step 10 (by decide)).turn
    simp only [Nat.reduceAdd,show pairRamp 11 = 3259 by decide] at *
    by_cases face : f 10 = 1
    · by_cases pos : 256 ≤ v 10
      · have := h pos (by omega) face
        omega
      omega
    have := back face
    omega
  | @step j lo ih =>
    change 11 ≤ j at lo
    obtain ⟨upper,away⟩ := ih (by omega)
    have g := (r.step j (by omega)).gain
    have h := (r.step j (by omega)).right
    have t := (r.step j (by omega)).turn
    rw [Nat.succ_eq_add_one]
    unfold pairRamp at *
    by_cases early : j < 18
    · by_cases face : f j = 1
      · by_cases pos : 256 ≤ v j
        · have := h pos (by omega) face
          omega
        omega
      have := away (by omega) face
      omega
    omega

theorem isolatedCost (code : MotionCode rom) (r : Recovery.Trace x b 24 v f)
    (calls : Calls rom x b v f air 10) (start : 0 ≤ v 0)
    (none : ∀ i, 1 ≤ i → i ≤ 9 → ¬ AirPair v f air i) :
    x (b+15) - x b ≤ 2368 ∧ lost x b + 9072 ≤ lost x (b+24) := by
  have first := isolated code r calls start none
  have ten := first 10 (by decide) (by decide)
  have speed (i : Nat) (h : i < 24) : v (i+1) ≤ pairEnvelope i := by
    unfold pairEnvelope
    split
    · subst i
      have := r.start
      have := (r.step 0 (by decide)).gain
      omega
    split
    · have := (first (i+1) (by omega) (by omega)).1
      omega
    exact (tail r (by omega) (fun away ↦ by have := (ten.2 away).1; omega)
      (i+1) (by omega) (by omega)).1
  have win (k : Nat) (h : k ≤ 24) : Window x b k pairEnvelope := by
    intro i time
    have := speed i (by omega)
    have := r.move i (by omega)
    have ok : ∀ j : Fin 24, 0 ≤ pairEnvelope j.val ∧ pairEnvelope j.val < 10496 :=
      by decide +kernel
    have : 0 ≤ pairEnvelope i ∧ pairEnvelope i < 10496 := ok ⟨i,by omega⟩
    omega
  have lead := charge (win 15 (by decide))
  have cost := charge (win 24 (by decide))
  rw [show deficit pairEnvelope 15 = 7232 by decide +kernel] at lead
  rw [show deficit pairEnvelope 24 = 9072 by decide +kernel] at cost
  unfold lost at lead
  exact ⟨by omega,cost⟩

/-- The camera needs eleven drift ticks. Their cost, the impact and
the subsequent recovery exceed the 576-tick room budget. -/
theorem airPairRequired (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (endpt : b+24 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (r : Recovery.Trace x b 24 v f) (calls : Calls rom x b v f air 10)
    (start : 0 ≤ v 0) : ∃ i, 1 ≤ i ∧ i ≤ 9 ∧ AirPair v f air i := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨lead,cost⟩ := isolatedCost code r calls start (fun i lo hi p ↦ bad ⟨i,lo,hi,p⟩)
  have pre := candidate.2.2.1 s opening
  have post := (budget24 code room short endpt).1
  obtain ⟨hit,pushes,_,_,_,_,rise,_⟩ := candidate.1
  unfold lost at *
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.isolatedCost
#print axioms Speedrun.Warps.Skid.airPairRequired
