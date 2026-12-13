import Speedrun.FlightCoast
import Speedrun.HeatCPU

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- Only ask about flag updates while the speed byte is positive and
below 25. No initial or final value is specified. -/
def HeatTrace (v : Nat → Int) (f : Nat → Nat) (hot : Nat → Bool) :=
  ∀ i, 5 ≤ i → i < 14 → 256 ≤ v i → v i < 6400 →
    HeatStep (v i) (v (i+1)) (f i) (f (i+1)) (hot i) (hot (i+1))

private def limit (j : Nat) : Int :=
  if j ≤ 7 then 335 + 416*(j : Int)
  else 3247 + 304*(min (j : Int) 14 - 7) + 456*max 0 ((j : Int)-14)

/-- Once cold and facing right on move seven, or cold and at
least 152 units slower, allow 304 per move. A 456 gain requires
starting away and ending right, spending that 152-unit difference. -/
theorem coldPrice (r : Recovery.Trace x b 21 v f) (target : FreezeSearch.Target x a b)
    (heat : HeatTrace v f hot) (cold : hot 7 = false)
    (away : f 7 ≠ 1 → v 7 ≤ 3095) :
    x (b+15) - x b ≤ 3056 ∧ lost x b + 7648 ≤ lost x (b+21) := by
  have speed (i : Nat) (hi : i ≤ 21) : v i ≤ limit i ∧
      (7 ≤ i → i ≤ 14 → hot i = false ∧ (f i ≠ 1 → v i ≤ limit i - 152)) := by
    induction i with
    | zero =>
      have := r.start
      simp [limit]
      omega
    | succ i ih =>
      by_cases early : i+1 ≤ 7
      · have := (r.early (i := i+1) (by omega) (by omega)).1
        simp only [limit,early,↓reduceIte]
        refine ⟨by omega,?_⟩
        intro lo _
        rw [show i+1 = 7 by omega]
        exact ⟨cold,away⟩
      obtain ⟨cap,flag⟩ := ih (by omega)
      have step := r.step i (by omega)
      have := step.gain
      by_cases mid : i < 14
      · obtain ⟨off,slow⟩ := flag (by omega) (by omega)
        have pos := noReset target r (j := i) (by omega) (by omega)
        have small : v i < 6400 := by
          have := (r.early (i := i) (by omega) (by omega)).1
          omega
        have h := heat i (by omega) mid pos small
        have := h.away off
        have := h.turn off
        have := step.right pos small
        have eq : limit (i+1) = limit i + 304 := by
          unfold limit
          rw [Int.min_eq_left (by omega),Int.max_eq_left (by omega),
            Int.min_eq_left (by omega),Int.max_eq_left (by omega)]
          split <;> split <;> omega
        rw [eq]
        exact ⟨by omega,fun _ _ ↦ ⟨h.keep off,by omega⟩⟩
      have eq : limit (i+1) = limit i + 456 := by
        unfold limit
        rw [Int.min_eq_right (by omega),Int.max_eq_right (by omega),
          Int.min_eq_right (by omega),Int.max_eq_right (by omega)]
        split <;> split <;> omega
      have nonneg : 0 ≤ limit i := by unfold limit; split <;> omega
      omega
  have win (k : Nat) (len : k ≤ 21) : Window x b k (fun i ↦ limit (i+1)) := by
    intro i time
    have := (speed (i+1) (by omega)).1
    have := r.move i (by omega)
    have all : ∀ j : Fin 21, 0 ≤ limit (j.val+1) ∧ limit (j.val+1) < 10496 := by decide
    have bound : 0 ≤ limit (i+1) ∧ limit (i+1) < 10496 := all ⟨i,by omega⟩
    dsimp only
    omega
  have lead := charge (win 15 (by decide))
  have cost := charge (win 21 (by decide))
  rw [show deficit (fun i ↦ limit (i+1)) 15 = 6544 by decide] at lead
  rw [show deficit (fun i ↦ limit (i+1)) 21 = 7648 by decide] at cost
  unfold lost at *
  omega

def FlightSeven (v : Nat → Int) (f : Nat → Nat) (air : Nat → Bool) :=
  FlightFive v f air ∧ air 5 = true ∧ air 6 = true ∧
    f 6 ≠ 1 ∧ f 7 ≠ 1 ∧ 2791 < v 7

theorem flightSeven (code : MotionCode rom) (r : Recovery.Trace x b 21 v f)
    (calls : Calls rom x b v f air 7) (start : 0 ≤ v 0)
    (candidate : FourTwo.Contender x a b) (urgent : Urgent x a b)
    (heat : HeatTrace v f hot) : FlightSeven v f air ∧ hot 5 = true ∧ hot 6 = true := by
  have five := flightFive code r calls start candidate urgent
  have upper (i : Nat) (hi : i ≤ 7) : v i < 6400 := by
    have := (r.early (i := i) (by omega) (by omega)).1
    omega
  have h5 := heat 5 (by decide) (by decide)
    (noReset candidate.1 r (by decide) (by decide)) (upper 5 (by decide))
  have h6 := heat 6 (by decide) (by decide)
    (noReset candidate.1 r (by decide) (by decide)) (upper 6 (by decide))
  have held : hot 7 = false → (f 7 ≠ 1 → v 7 ≤ 3095) → False := by
    intro cold away
    obtain ⟨lead,loss⟩ := coldPrice r candidate.1 heat cold away
    exact urgent.excludes candidate (by omega) (by omega)
  have on : hot 6 = true := by
    cases eq : hot 6 with
    | true => rfl
    | false =>
      exfalso
      apply held (h6.keep eq)
      intro away
      have := r.early (i := 6) (by decide) (by decide)
      have := h6.turn eq
      have := h6.away eq away
      simp only [Nat.reduceAdd] at *
      omega
  have fifth : f 5 ≠ 1 ∧ 2000 ≤ v 5 ∧ v 5 ≤ 2375 := (five.2.2 4 (by decide)).2
  have away : f 6 ≠ 1 := fun h ↦ by have := h5.clear fifth.1 h; simp_all
  have last : f 7 ≠ 1 := fun h ↦ held (h6.clear away h) (fun bad ↦ False.elim (bad h))
  have six : 2415 < v 6 ∧ v 6 ≤ 2791 := by
    have := five.1
    have := (r.early (i := 6) (by decide) (by decide)).2 away
    omega
  have seven : 2791 < v 7 := by
    apply Int.lt_of_not_ge
    intro slow
    have earlier (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 6) : f i ≠ 1 := by
      by_cases endpt : i = 6
      · rwa [endpt]
      have h := (five.2.2 (i-1) (by omega)).2.1
      rwa [show i-1+1 = i by omega] at h
    obtain ⟨lead,loss⟩ := seventhCoast r earlier slow
    exact urgent.excludes candidate lead (by omega)
  refine ⟨⟨five,?_,?_,away,last,seven⟩,?_,on⟩
  · cases eq : air 5 with
    | true => rfl
    | false =>
      have := (Call.bounds code (calls 5 (by decide))).2.2.2 (.inl eq)
        (by omega) (by omega) away
      simp only [Nat.reduceAdd] at *
      omega
  · cases eq : air 6 with
    | true => rfl
    | false =>
      have := (Call.bounds code (calls 6 (by decide))).2.2.2 (.inl eq)
        (by omega) (by omega) last
      simp only [Nat.reduceAdd] at *
      omega
  · cases eq : hot 5 with
    | true => rfl
    | false => have := h5.keep eq; simp_all

/-- Track the nonzero status of $0703 from one call to the next.
This is optional evidence alongside the ordinary movement calls. -/
def LinkedCalls (rom : ROM) (v : Nat → Int) (f : Nat → Nat) (hot : Nat → Bool) :=
  ∀ i, 5 ≤ i → i < 14 →
    Linked rom (v i) (v (i+1)) (f i) (f (i+1)) (hot i) (hot (i+1))

theorem LinkedCalls.trace (code : MotionCode rom) (select : Selector.Selector rom)
    (animation : Animation rom) (linked : LinkedCalls rom v f hot) : HeatTrace v f hot :=
  fun i lo hi ↦ (linked i lo hi).step code select animation

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.flightSeven
#print axioms Speedrun.Warps.Skid.LinkedCalls.trace
#print axioms Speedrun.Warps.Skid.coldPrice
