import Speedrun.FinalEnd

namespace Speedrun.Warps.WorldStore
open Skid

/-- Both moves gain more than any ordinary acceleration can explain.
On move one the speed has just reset, so 33 already suffices. -/
def LastPair (x : Nat → Int) (b i j : Nat) :=
  201 ≤ i ∧ i ≤ 204 ∧ i+7 ≤ j ∧ j ≤ i+9 ∧ j < b ∧
    (97 ≤ x (i+1)-x i ∨ (i = 201 ∧ 33 ≤ x (i+1)-x i)) ∧
    (i = 201 → 469*256 ≤ x 203) ∧
    97 ≤ x (j+1)-x j ∧ x (j+1) < 479*256

/-- Even a release on tick 213 needs at least 477 + 96/256 pixels
by tick 212. Select the two advances from this common prefix. -/
theorem FinalWindow.pair (window : FinalWindow x n a b) (right : x (a+1) < 469*256) :
    ∃ i j, LastPair x b i j := by
  obtain ⟨_,_,rfl,_,_,cap,_,ends⟩ := window
  change x 201 < 469*256 at right
  have left : 477*256+96 ≤ x 212 := by
    rcases ends with ⟨rfl,lo,_⟩ | ⟨rfl,lo,_⟩
    · omega
    have : x 213 - x 212 ≤ 256 := cap 212 (by decide) (by decide)
    omega
  have d1 : x 202-x 201 ≤ 256 := cap 201 (by decide) (by omega)
  have d2 : x 203-x 202 ≤ 256 := cap 202 (by decide) (by omega)
  have d3 : x 204-x 203 ≤ 256 := cap 203 (by decide) (by omega)
  have d4 : x 205-x 204 ≤ 256 := cap 204 (by decide) (by omega)
  have mid := driftSegment cap (p := 205) (q := 208) (by decide) (by decide) (by omega)
  have d8 : x 209-x 208 ≤ 256 := cap 208 (by decide) (by omega)
  have d9 : x 210-x 209 ≤ 256 := cap 209 (by decide) (by omega)
  have d10 : x 211-x 210 ≤ 256 := cap 210 (by decide) (by omega)
  have d11 : x 212-x 211 ≤ 256 := cap 211 (by decide) (by omega)
  have finish : b = 212 ∧ 477*256+160 ≤ x 212 ∨
      b = 213 ∧ 478*256+96 ≤ x 213 ∧ x 213 < 479*256 := by
    rcases ends with ⟨rfl,lo,_⟩ | ⟨rfl,lo,hi,_⟩
    · exact .inl ⟨rfl,lo⟩
    exact .inr ⟨rfl,lo,hi⟩
  -- If the first two moves fall short, less than 160 units remain to lose.
  by_cases early : x 203 < 469*256
  · exact ⟨203,210,by simp [LastPair]; omega⟩
  -- A rapid first move can use any of moves eight to ten. If all
  -- three are slow, use one of the final two moves instead.
  by_cases first : 33 ≤ x 202-x 201
  · by_cases eight : 97 ≤ x 209-x 208
    · exact ⟨201,208,by simp [LastPair]; omega⟩
    by_cases nine : 97 ≤ x 210-x 209
    · exact ⟨201,209,by simp [LastPair]; omega⟩
    by_cases ten : 97 ≤ x 211-x 210
    · exact ⟨201,210,by simp [LastPair]; omega⟩
    by_cases last : x 212-x 211 ≤ 96
    · exact ⟨203,212,by simp [LastPair]; omega⟩
    by_cases second : 97 ≤ x 203-x 202
    · exact ⟨202,211,by simp [LastPair]; omega⟩
    exact ⟨203,211,by simp [LastPair]; omega⟩
  -- A slow first move plus one miss in each of three disjoint
  -- pairs would cost at least 224 + 3 × 160 = 704.
  by_cases one : 97 ≤ x 203-x 202 ∧ 97 ≤ x 210-x 209
  · exact ⟨202,209,by simp [LastPair]; omega⟩
  by_cases two : 97 ≤ x 204-x 203 ∧ 97 ≤ x 211-x 210
  · exact ⟨203,210,by simp [LastPair]; omega⟩
  exact ⟨204,211,by simp [LastPair]; omega⟩

theorem LastPair.gate (window : FinalWindow x n a b) (right : x (a+1) < 469*256)
    (pair : LastPair x b i j) : FinalGate x a b i j := by
  obtain ⟨_,_,rfl,_,_,cap,_,ends⟩ := window
  obtain ⟨lo,hi,gap,limit,inside,one,align,two,stop⟩ := pair
  have pre := driftSegment cap (p := 201) (q := i+1) (by decide) (by omega) (by omega)
  have post := driftSegment cap (p := i+1) (q := b) (by omega) (by omega) (by omega)
  change x 201 < 469*256 at right
  refine ⟨⟨by omega,gap,by omega,.inl (by omega),by omega,by omega,by omega,?_⟩,
    limit,stop,by omega,by omega,cap,.inr (.inl two)⟩
  intro t lower upper
  have := driftSegment cap (p := 201) (q := t+1) (by decide) (by omega) (by omega)
  have := driftSegment cap (p := t+1) (q := b) (by omega) (by omega) (by omega)
  by_cases eq : t+1 = 203
  · have : x (t+1) = x 203 := congrArg x eq
    omega
  omega

#print axioms FinalWindow.pair
#print axioms LastPair.gate
end Speedrun.Warps.WorldStore
