import Speedrun.FinalEnd
import Speedrun.FirstWallRange

namespace Speedrun.Warps.WorldStore
open Skid

/-- Both moves gain more than any ordinary acceleration can explain.
On move one the speed has just reset, so 33 already suffices. -/
def LastPair (x : Nat → Int) (a b i j : Nat) :=
  a+1 ≤ i ∧ i ≤ a+4 ∧ i+7 ≤ j ∧ j ≤ i+9 ∧ j < b ∧
    (97 ≤ x (i+1)-x i ∨ (i = a+1 ∧ 33 ≤ x (i+1)-x i)) ∧
    (i = a+1 → 469*256 ≤ x (a+3)) ∧
    97 ≤ x (j+1)-x j ∧ x (j+1) < 479*256

/-- For long drifts the clock forces a common minimum by move
eleven. On shorter drifts the recovery limit is already enough. -/
theorem FirstWallRange.pair (window : FirstWallRange x a b) :
    ∃ i j, LastPair x a b i j := by
  obtain ⟨_,right,cap,⟨lo,hi⟩,cost,far,late⟩ := window
  have d1 : x (a+2)-x (a+1) ≤ 256 := cap (a+1) (by omega) (by omega)
  have d2 : x (a+3)-x (a+2) ≤ 256 := cap (a+2) (by omega) (by omega)
  have d3 : x (a+4)-x (a+3) ≤ 256 := cap (a+3) (by omega) (by omega)
  have d4 : x (a+5)-x (a+4) ≤ 256 := cap (a+4) (by omega) (by omega)
  have mid := driftSegment cap (p := a+5) (q := a+8) (by omega) (by omega) (by omega)
  have d8 : x (a+9)-x (a+8) ≤ 256 := cap (a+8) (by omega) (by omega)
  have d9 : x (a+10)-x (a+9) ≤ 256 := cap (a+9) (by omega) (by omega)
  by_cases nine : b = a+10
  · subst b
    exact ⟨a+1,a+8,by simp [LastPair, Nat.add_assoc]; omega⟩
  have d10 : x (a+11)-x (a+10) ≤ 256 := cap (a+10) (by omega) (by omega)
  by_cases ten : b = a+11
  · subst b
    by_cases first : 33 ≤ x (a+2)-x (a+1)
    · by_cases eight : 97 ≤ x (a+9)-x (a+8)
      · exact ⟨a+1,a+8,by simp [LastPair, Nat.add_assoc]; omega⟩
      by_cases next : 97 ≤ x (a+10)-x (a+9)
      · exact ⟨a+1,a+9,by simp [LastPair, Nat.add_assoc]; omega⟩
      exact ⟨a+1,a+10,by simp [LastPair, Nat.add_assoc]; omega⟩
    exact ⟨a+2,a+9,by simp [LastPair, Nat.add_assoc]; omega⟩
  have d11 : x (a+12)-x (a+11) ≤ 256 := cap (a+11) (by omega) (by omega)
  have later (h : a+13 ≤ b) : 478*256+96 ≤ x (a+13) := by
    have := driftSegment cap (p := a+13) (q := b) (by omega) h (by omega)
    have := late h
    omega
  have left : 477*256+96 ≤ x (a+12) := by
    by_cases eq : b = a+12
    · subst b; omega
    have d12 : x (a+13)-x (a+12) ≤ 256 := cap (a+12) (by omega) (by omega)
    have := later (by omega)
    omega
  have finish : a+13 ≤ b ∧ 478*256+96 ≤ x (a+13) ∧ x (a+13)-x (a+12) ≤ 256 ∨
      b = a+12 ∧ 477*256+160 ≤ x (a+12) := by
    by_cases eq : b = a+12
    · subst b; omega
    exact .inl ⟨by omega,later (by omega),cap (a+12) (by omega) (by omega)⟩
  -- If the first two moves fall short, less than 160 units remain to lose.
  by_cases early : x (a+3) < 469*256
  · exact ⟨a+3,a+10,by simp [LastPair, Nat.add_assoc]; omega⟩
  -- A rapid first move can use any of moves eight to ten. If all
  -- three are slow, use move eleven or twelve instead.
  by_cases first : 33 ≤ x (a+2)-x (a+1)
  · by_cases eight : 97 ≤ x (a+9)-x (a+8)
    · exact ⟨a+1,a+8,by simp [LastPair, Nat.add_assoc]; omega⟩
    by_cases nine : 97 ≤ x (a+10)-x (a+9)
    · exact ⟨a+1,a+9,by simp [LastPair, Nat.add_assoc]; omega⟩
    by_cases ten : 97 ≤ x (a+11)-x (a+10)
    · exact ⟨a+1,a+10,by simp [LastPair, Nat.add_assoc]; omega⟩
    by_cases last : x (a+12)-x (a+11) ≤ 96
    · exact ⟨a+3,a+12,by simp [LastPair, Nat.add_assoc]; omega⟩
    by_cases second : 97 ≤ x (a+3)-x (a+2)
    · exact ⟨a+2,a+11,by simp [LastPair, Nat.add_assoc]; omega⟩
    exact ⟨a+3,a+11,by simp [LastPair, Nat.add_assoc]; omega⟩
  -- A slow first move plus one miss in each of three disjoint
  -- pairs would cost at least 224 + 3 × 160 = 704.
  by_cases one : 97 ≤ x (a+3)-x (a+2) ∧ 97 ≤ x (a+10)-x (a+9)
  · exact ⟨a+2,a+9,by simp [LastPair, Nat.add_assoc]; omega⟩
  by_cases two : 97 ≤ x (a+4)-x (a+3) ∧ 97 ≤ x (a+11)-x (a+10)
  · exact ⟨a+3,a+10,by simp [LastPair, Nat.add_assoc]; omega⟩
  exact ⟨a+4,a+11,by simp [LastPair, Nat.add_assoc]; omega⟩

theorem LastPair.gate (window : FirstWallRange x a b)
    (pair : LastPair x a b i j) : FinalGate x a b i j := by
  obtain ⟨_,right,cap,time,cost,far,late⟩ := window
  have bound : (467*256+96) + 256*((b:Int)-a-2) ≤ x b := by
    by_cases long : a+13 ≤ b
    · have := late long
      omega
    omega
  obtain ⟨lo,hi,gap,limit,inside,one,align,two,stop⟩ := pair
  have pre := driftSegment cap (p := a+1) (q := i+1) (by omega) (by omega) (by omega)
  have post := driftSegment cap (p := i+1) (q := b) (by omega) (by omega) (by omega)
  refine ⟨⟨by omega,gap,by omega,.inl (by omega),by omega,by omega,by omega,?_⟩,
    limit,stop,by omega,by omega,cap,.inr (.inl two)⟩
  intro t lower upper
  have := driftSegment cap (p := a+1) (q := t+1) (by omega) (by omega) (by omega)
  have := driftSegment cap (p := t+1) (q := b) (by omega) (by omega) (by omega)
  by_cases eq : t+1 = a+3
  · have : x (t+1) = x (a+3) := congrArg x eq
    omega
  omega

#print axioms FirstWallRange.pair
#print axioms LastPair.gate
end Speedrun.Warps.WorldStore
