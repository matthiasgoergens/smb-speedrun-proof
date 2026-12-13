import Speedrun.LowerPassage

namespace Speedrun.Warps.Skid
open Selector NES

/-- A side check after landing, with the actual wall return. The
probe pixel may differ from the exit pixel until speed is known. -/
def LandingSide (rom : ROM) (x v : Int) :=
  ∃ (s u : CPU) (y : Nat) (m : RAM), 72 ≤ y ∧ y < 184 ∧
    (∀ test, leftPass rom (sideColumn s (coord u.ram/256).toNat y) test = test m) ∧
    Side.Route rom 0xdd66 m u.ram ∧
    check rom (fun r ↦ decide (coord r = x ∧ (velocity r).units = v)) 36 0xdf4b u = true

theorem LandingSide.slow (wall : ImpedeBlock rom) (loop : Side.Code rom)
    (strip : StripCode rom) (path : LandingSide rom x v)
    (low : 474*256 ≤ x) (high : x < 478*256) : v ≤ 255 := by
  apply Int.le_of_not_gt
  intro fast
  obtain ⟨s,u,y,m,lo,hi,seen,route,exit⟩ := path
  obtain ⟨pos,speed⟩ := retained wall u (by omega : 256 ≤ v) exit
  have first := strip s (coord u.ram/256).toNat y (by omega) (by omega) lo hi
  rw [seen,beq_iff_eq] at first
  have right := Side.keep loop route first
  have result := right_wall wall u (fun p w _ ↦ decide (p = x ∧ w = v))
  rw [sameStore u _ _ right,exit,speed] at result
  simp only [ite_eq_right (by omega : ¬ v < 0),eq_comm (a := true),decide_eq_true_eq] at result
  omega

/-- At an airborne pickup the foot correction and snap may both
be absent. Allow any such omission below pixel 477 if it preserves
the lower region. Require a regular update on the very next move
and the side trace if that move lands inside the narrow strip. -/
def CoinSteps (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int) (air : Nat → Bool)
    (u : Nat → LowerState) :=
  StripCode rom ∧ ∃ skip : Nat → Bool, ∀ j < 10, (u j).belowTop →
    if skip j then
      (u j).mode ≠ 0 ∧ (u (j+1)).belowTop ∧ x (b+j+1) < 477*256 ∧
      skip (j+1) = false ∧
      (j+1 < 10 → air (j+1) = true → (u (j+1+1)).mode = 0 →
        474*256 ≤ x (b+j+1+1) → x (b+j+1+1) < 478*256 →
        LandingSide rom (x (b+j+1+1)) (v (j+1+1)))
    else
      ∃ step : LowerUpdate rom (u j) (u (j+1)) (air j),
        air j = true → 256 ≤ v (j+1) → 474*256 ≤ x (b+j+1) → x (b+j+1) < 488*256 →
          step.probes (x (b+j+1)) (v (j+1))

theorem CoinSteps.observe (code : PairCode rom) (brick : LowerHeadCode rom)
    (loop : Side.Code rom) (path : CoinSteps rom x b v air u) (initial : (u 0).belowTop)
    (lo : 1 ≤ i) (hi : i ≤ 9) (pair : AirPair v f air i)
    (bounds : ∀ j ≤ i+1, 474*256 ≤ x (b+j) ∧ x (b+j) < 488*256)
    (advance : x (b+i+1) - x (b+i) ≤ 176) : PairObservation rom x b v i := by
  obtain ⟨strip,skip,calls⟩ := path
  have inside (j : Nat) (h : j ≤ 10) : (u j).belowTop := by
    induction j with
    | zero => exact initial
    | succ j ih =>
      have prior := ih (by omega)
      have update := calls j h prior
      split at update
      · exact update.2.1
      obtain ⟨step,_⟩ := update
      exact (step.belowTop code brick prior).1
  have contact (j : Nat) (h : j ≤ i) (fly : air j = true) (fast : 256 ≤ v (j+1))
      (ordinary : skip j = false) :
      FeetContact rom (x (b+j+1)) (v (j+1)) ∨ ((u j).mode ≠ 0 ∧ (u (j+1)).mode = 0) := by
    have prior := inside j (by omega)
    have update := calls j (by omega) prior
    simp only [ordinary,Bool.false_eq_true,↓reduceIte] at update
    obtain ⟨step,probe⟩ := update
    have range := bounds (j+1) (by omega)
    rw [← Nat.add_assoc] at range
    exact step.belowContact code brick prior fly (probe fly fast range.1 range.2)
  obtain ⟨one,two,_,_,speed,next⟩ := pair
  have eq : i-1+1 = i := by omega
  have second (ordinary : skip i = false) := contact i (by omega) two (by omega) ordinary
  cases first : skip (i-1) with
  | false =>
    have hit := contact (i-1) (by omega) one (by rw [eq]; omega) first
    rw [Nat.add_assoc,eq] at hit
    rcases hit with foot | ⟨_,land⟩
    · exact .inl (.inl foot)
    have update := calls i (by omega) (inside i (by omega))
    split at update
    · exact (update.1 land).elim
    rename_i normal
    exact .inr (.inr (.inl ((second (Bool.eq_false_iff.mpr normal)).resolve_right (fun h ↦ h.1 land))))
  | true =>
    have pickup := calls (i-1) (by omega) (inside _ (by omega))
    simp only [first,↓reduceIte,Nat.add_assoc,eq] at pickup
    obtain ⟨_,_,near,normal,side⟩ := pickup
    rcases second normal with foot | ⟨_,land⟩
    · exact .inr (.inr (.inl foot))
    have low := (bounds (i+1) (by omega)).1
    rw [Nat.add_assoc] at advance
    have high : x (b+(i+1)) < 478*256 := by omega
    have := (side (by omega) two land low high).slow code.wall loop strip low high
    omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.CoinSteps.observe
