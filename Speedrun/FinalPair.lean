import Speedrun.FinalEnd

namespace Speedrun.Warps.WorldStore
open Skid

/-- A first advance on move two, three or four and a later
advance whose outgoing speed can be bounded. -/
def LastPair (x : Nat → Int) (b i j : Nat) :=
  202 ≤ i ∧ i ≤ 204 ∧ i+7 ≤ j ∧ j ≤ i+9 ∧ j < b ∧
    33 ≤ x (i+1)-x i ∧ 0 < x (j+1)-x j ∧ x (j+1) < 479*256 ∧
    ((33 ≤ x (j+1)-x j ∧ 97 ≤ x j-x (j-1)) ∨ 97 ≤ x (j+1)-x j ∨ j+1=b)

private theorem shortPair {x : Nat → Int} (cap : DriftCapAt x 200 212)
    (left : 477*256+160 ≤ x 212) (right : x 201 < 469*256)
    (stop : x 212 < 479*256) : ∃ i j, LastPair x 212 i j := by
  have step (t : Nat) (l : 201 ≤ t) (h : t < 212) := cap t l h
  have d1 := step 201 (by decide) (by decide)
  have d2 := step 202 (by decide) (by decide)
  have d3 := step 203 (by decide) (by decide)
  have d4 := step 204 (by decide) (by decide)
  have mid := driftSegment cap (p := 205) (q := 208) (by decide) (by decide) (by decide)
  have d8 := step 208 (by decide) (by decide)
  have d9 := step 209 (by decide) (by decide)
  have d10 := step 210 (by decide) (by decide)
  have d11 := step 211 (by decide) (by decide)
  simp only [Nat.reduceAdd] at *
  by_cases release : 0 < x 212-x 211
  · obtain ⟨i,lo,hi,gain⟩ : ∃ i, 202 ≤ i ∧ i ≤ 204 ∧ 33 ≤ x (i+1)-x i := by
      by_cases second : 33 ≤ x 203-x 202
      · exact ⟨202,by decide,by decide,second⟩
      by_cases third : 33 ≤ x 204-x 203
      · exact ⟨203,by decide,by decide,third⟩
      exact ⟨204,by decide,by decide,show 33 ≤ x 205-x 204 by omega⟩
    exact ⟨i,211,lo,hi,by omega,by omega,by decide,gain,release,stop,.inr (.inr rfl)⟩
  by_cases ten : 97 ≤ x 211-x 210
  · by_cases second : 33 ≤ x 203-x 202
    · exact ⟨202,210,by decide,by decide,by decide,by decide,by decide,second,
        show 0 < x 211-x 210 by omega,show x 211 < 479*256 by omega,.inr (.inl ten)⟩
    refine ⟨203,210,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,.inr (.inl ten)⟩
    all_goals simp only [Nat.reduceAdd]; omega
  refine ⟨202,209,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,?_⟩
  all_goals simp only [Nat.reduceAdd, Nat.reduceSub] <;> omega

private theorem longPair {x : Nat → Int} (cap : DriftCapAt x 200 213)
    (left : 478*256+96 ≤ x 213) (right : x 201 < 469*256)
    (stop : x 213 < 479*256) : ∃ i j, LastPair x 213 i j := by
  have d1 := cap 201 (by decide) (by decide)
  have d2 := cap 202 (by decide) (by decide)
  have d3 := cap 203 (by decide) (by decide)
  have d4 := cap 204 (by decide) (by decide)
  have mid := driftSegment cap (p := 205) (q := 209) (by decide) (by decide) (by decide)
  have d9 := cap 209 (by decide) (by decide)
  have d10 := cap 210 (by decide) (by decide)
  have d11 := cap 211 (by decide) (by decide)
  have d12 := cap 212 (by decide) (by decide)
  simp only [Nat.reduceAdd] at *
  by_cases release : 0 < x 213-x 212
  · by_cases third : 33 ≤ x 204-x 203
    · exact ⟨203,212,by decide,by decide,by decide,by decide,by decide,third,release,stop,.inr (.inr rfl)⟩
    by_cases fourth : 33 ≤ x 205-x 204
    · exact ⟨204,212,by decide,by decide,by decide,by decide,by decide,fourth,release,stop,.inr (.inr rfl)⟩
    by_cases nine : 97 ≤ x 210-x 209
    · exact ⟨202,209,by decide,by decide,by decide,by decide,by decide,
        show 33 ≤ x 203-x 202 by omega,show 0 < x 210-x 209 by omega,
        show x 210 < 479*256 by omega,.inr (.inl nine)⟩
    refine ⟨202,210,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,.inr (.inl ?_)⟩
    all_goals simp only [Nat.reduceAdd]; omega
  by_cases one : 33 ≤ x 203-x 202 ∧ 97 ≤ x 210-x 209
  · exact ⟨202,209,by decide,by decide,by decide,by decide,by decide,one.1,
      show 0 < x 210-x 209 by omega,show x 210 < 479*256 by omega,.inr (.inl one.2)⟩
  by_cases two : 33 ≤ x 204-x 203 ∧ 97 ≤ x 211-x 210
  · exact ⟨203,210,by decide,by decide,by decide,by decide,by decide,two.1,
      show 0 < x 211-x 210 by omega,show x 211 < 479*256 by omega,.inr (.inl two.2)⟩
  refine ⟨204,211,by decide,by decide,by decide,by decide,by decide,?_,?_,?_,.inr (.inl ?_)⟩
  all_goals simp only [Nat.reduceAdd]; omega

theorem FinalWindow.pair (window : FinalWindow x n a b) (right : x (a+1) < 469*256) :
    ∃ i j, LastPair x b i j := by
  obtain ⟨_,_,rfl,_,_,cap,_,⟨rfl,lo,hi,_⟩ | ⟨rfl,lo,hi,_⟩⟩ := window
  · exact shortPair cap lo right (by omega)
  exact longPair cap lo right hi

theorem LastPair.gate (window : FinalWindow x n a b) (right : x (a+1) < 469*256)
    (pair : LastPair x b i j) : FinalGate x a b i j := by
  obtain ⟨_,_,rfl,_,_,cap,_,ends⟩ := window
  obtain ⟨lo,hi,gap,limit,inside,one,two,stop,reason⟩ := pair
  have pre := driftSegment cap (p := 201) (q := i+1) (by decide) (by omega) (by omega)
  have post := driftSegment cap (p := i+1) (q := b) (by omega) (by omega) (by omega)
  change x 201 < 469*256 at right
  refine ⟨⟨by omega,gap,inside,.inl one,two,by omega,by omega,?_⟩,
    limit,stop,by omega,by omega,cap,reason⟩
  intro t lower upper
  have := driftSegment cap (p := 201) (q := t+1) (by decide) (by omega) (by omega)
  have := driftSegment cap (p := t+1) (q := b) (by omega) (by omega) (by omega)
  omega

#print axioms FinalWindow.pair
#print axioms LastPair.gate
end Speedrun.Warps.WorldStore
