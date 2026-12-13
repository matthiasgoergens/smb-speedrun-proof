import Speedrun.DriftLanding
import Speedrun.MediumFlight

namespace Speedrun.Warps.Skid
open Selector

/-- Evidence only from the last entry into the wall. A vertical
trace is needed only if an advance still occurs eight ticks later.
The five-pixel bound applies to integer Y, allowing fractional carry. -/
structure TerminalFall (rom : ROM) (x y v : Nat → Int) (i b : Nat) (g : Int) : Prop where
  rate : 96 ≤ g
  cap : ∀ t, i ≤ t → t < b → x (t+1) - x t ≤ 256
  advance : ∀ t, i ≤ t → t < b → x t < x (t+1) →
    117*256 ≤ y t ∧ y t < 176*256 ∧ 1280 ≤ y t%4096 ∧ 0 ≤ v t
  step : ∀ j, i+8 ≤ j → j < b → x j < x (j+1) → ∀ t, i ≤ t → t < j →
    y t + v t ≤ y (t+1) ∧ min 1024 (v t + g) ≤ v (t+1) ∧
    y (t+1)/256 ≤ y t/256 + 5
  landing : ∀ j, i+8 ≤ j → j < b → x j < x (j+1) → ∀ t, i < t → t < j →
    x (t+1) ≤ x t → y t%4096 < 1280 → LandingTrace rom (x (t+1)) (y t) (v t)
  phase : g ≤ 100 → 0 ≤ v i → v i ≤ 15 →
    ∃ origin holding, SafeOrigin (y i/4096) origin ∧ MediumFlight origin holding (y i) (v i)

/-- The last crossing cannot lead to a ninth pixel of travel. A
change of row would have to pass a landing probe at positive speed. -/
theorem TerminalFall.release (floor : BandCode rom) (fall : TerminalFall rom x y v i b g)
    (start : 1 ≤ i) (time : i ≤ b) (duration : b ≤ i+15)
    (left : x i < 469*256) (after : ∀ t, i < t → t ≤ b → 469*256 ≤ x t) :
    x b < 477*256 := by
  apply Int.lt_of_not_ge
  intro far
  obtain ⟨p,j,l,gap,h,prior,one,two⟩ :=
    separated (a := i-1) (b := b) (k := 8) (x := x)
      (fun t lo hi ↦ fall.cap t (by omega) hi)
      (by rw [show i-1+1 = i by omega]; omega) (by omega)
  rw [show i-1+1 = i by omega] at l prior
  have eq : p = i := by
    by_cases lt : i < p
    · have := after p lt (by omega)
      omega
    omega
  subst p
  obtain ⟨low,_,band,down⟩ := fall.advance i (by omega) (by omega) one
  obtain ⟨_,high,_,_⟩ := fall.advance j (by omega) h two
  have step := fall.step j gap h two
  have rate := fall.rate
  have reach (t : Nat) (lo : i ≤ t) (hi : t ≤ b) :
      x t ≤ x i + 256*((t : Int)-i) := by
    induction lo with
    | refl => omega
    | @step t lo ih =>
      change i ≤ t at lo
      have := ih (by omega)
      have := fall.cap t lo hi
      rw [Nat.succ_eq_add_one]
      omega
  have descent (t : Nat) (lo : i ≤ t) (hi : t ≤ j) :
      0 ≤ v t ∧ (i < t → 0 < v t) ∧ y i ≤ y t ∧ y t < 4096*(y i/4096+1) := by
    induction lo with
    | refl => omega
    | @step t lo ih =>
      change i ≤ t at lo
      have prev := ih (by omega)
      obtain ⟨dy,dv,cap⟩ := step t lo hi
      rw [Nat.succ_eq_add_one]
      refine ⟨by omega,by omega,by omega,?_⟩
      apply Int.lt_of_not_ge
      intro cross
      have window : y (t+1)%4096 < 1280 := by omega
      have pause : x (t+1+1) ≤ x (t+1) := by
        apply Int.le_of_not_gt
        intro adv
        have := (fall.advance (t+1) (by omega) (by omega) adv).2.2.1
        omega
      have before : t+1 < j := by
        by_cases e : t+1 = j
        · rw [e] at pause; omega
        omega
      have upper : y (t+1) ≤ y j := by
        have aux (u : Nat) (a : t+1 ≤ u) (c : u ≤ j) : y (t+1) ≤ y u ∧ 0 ≤ v u := by
          induction a with
          | refl => omega
          | @step u a ih =>
            change t+1 ≤ u at a
            rw [Nat.succ_eq_add_one]
            have := ih (by omega)
            have := step u (by omega) c
            omega
        exact (aux j (by omega) (by omega)).1
      have obs := fall.landing j gap h two (t+1) (by omega) before pause window
      have := reach (t+1+1) (by omega) (by omega)
      have := obs.stop floor (after _ (by omega) (by omega)) (by omega)
        (by omega) (by omega) window
      omega
  have last := descent j (by omega) (by omega)
  obtain ⟨limit,slow,distance⟩ := (bandSpan (y := y) (v := v) i j (by omega) rate down
    (by omega) (fun t lo hi ↦ ⟨(step t lo hi).1,(step t lo hi).2.1⟩)).2.2.2 gap
  obtain ⟨_,_,safe,flight⟩ := fall.phase limit down slow
  have := flight.miss safe down slow
  omega

/-- Earlier launches, landings and changes of row are unrestricted. -/
def TerminalCoverage (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  ∀ i, a+1 ≤ i → i < b → x i < 469*256 →
    (∀ t, i < t → t ≤ b → 469*256 ≤ x t) →
    ∃ y v g, TerminalFall rom x y v i b g

theorem TerminalCoverage.bound (floor : BandCode rom) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (right : x (a+1) < 469*256)
    (cover : TerminalCoverage rom x a b) : x b < 477*256 := by
  have duration := (shortlist candidate opening).1
  have length := candidate.1.2.2.1
  obtain ⟨i,lo,hi,left,after⟩ := lastBelow (b := b) (by omega) right
  by_cases last : i = b
  · subst i; omega
  obtain ⟨_,_,_,fall⟩ := cover i lo (by omega) left after
  exact fall.release floor (by omega) hi (by omega) left after

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.TerminalFall.release
#print axioms Speedrun.Warps.Skid.TerminalCoverage.bound
