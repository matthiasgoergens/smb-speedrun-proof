import Speedrun.LongFall

namespace Speedrun.World11.Castle

/-- A late airborne update, or contact with the top of the pole base.
Base contact needs the right foot at X ≥ 3168. The landing snap keeps
the fractional Y and clears the vertical speed. -/
def TailStep (i : Nat) (y v nextY nextV : Int) : Prop :=
  (World11.Descent.Air 96 y v nextY nextV) ∨
  (∃ x, Approach (i+1) x ∧ -512 ≤ x ∧ nextY < 161*256 ∧ nextV ≤ 0)

/-- At tick 234 a deep contact requires sufficient vertical speed.
From tick 225 there are nine acceleration updates. Any intervening
landing on the base is too late to drop back into the band. -/
theorem tail_speed (y v : Nat → Int)
    (falling : 0 ≤ v 225)
    (steps : ∀ i, 225 ≤ i → i < 234 → TailStep i (y i) (v i) (y (i+1)) (v (i+1)))
    (deep : 165*256 ≤ y 234) : 864 ≤ v 234 := by
  have before (n : Nat) (time : n ≤ 7) : 96*(n : Int) ≤ v (225+n) := by
    induction n with
    | zero => simpa using falling
    | succ n ih =>
      have prev := ih (by omega)
      rcases steps (225+n) (by omega) (by omega) with ⟨_,speed⟩ | ⟨x,path,near,_⟩
      · rw [← Nat.add_assoc]
        omega
      · have := approach_bound path (by omega)
        omega
  have prev : 672 ≤ v 232 := before 7 (by decide)
  have terminal (i : Nat) (lo : 232 ≤ i) (hi : i < 234) :
      World11.Descent.Air 96 (y i) (v i) (y (i+1)) (v (i+1)) ∨
      (y (i+1) < 161*256 ∧ v (i+1) ≤ 0) := by
    rcases steps i (by omega) hi with air | ⟨_,_,_,snap⟩
    · exact .inl air
    · exact .inr snap
  have a := terminal 232 (by decide) (by decide)
  have b := terminal 233 (by decide) (by decide)
  simp [World11.Descent.Air] at a b
  omega

theorem leaves_band (y v : Nat → Int) (speed : 864 ≤ v 234)
    (steps : ∀ i, 234 ≤ i → i < 237 → TailStep i (y i) (v i) (y (i+1)) (v (i+1)))
    (deep : ∀ i, 234 ≤ i → i ≤ 237 → 165*256 ≤ y i ∧ y i < 176*256) :
    False := by
  have advance (i : Nat) (lo : 234 ≤ i) (hi : i < 237) :
      World11.Descent.Air 96 (y i) (v i) (y (i+1)) (v (i+1)) := by
    rcases steps i (by omega) hi with air | ⟨_,_,_,snap,_⟩
    · exact air
    have := deep (i+1) (by omega) hi
    omega
  have a := advance 234 (by decide) (by decide)
  have b := advance 235 (by decide) (by decide)
  have c := advance 236 (by decide) (by decide)
  simp [World11.Descent.Air] at a b c
  have := deep 234 (by decide) (by decide)
  have := deep 237 (by decide) (by decide)
  omega

end Speedrun.World11.Castle
