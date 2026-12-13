import Speedrun.GateSpan

namespace Speedrun.Warps.WorldStore
open Skid FreezeSearch Offsets

theorem twoPairs {x : Nat → Int} (front : a+1 ≤ z ∧ z ≤ a+2 ∧ z+9 ≤ b)
    (loss : slip x a b ≤ 383)
    (seg : ∀ p q, a+1 ≤ p → p ≤ q → q ≤ b → x q - x p ≤ 256*((q:Int)-p)) :
    ∃ i, z ≤ i ∧ i ≤ z+1 ∧ 65 ≤ x (i+1)-x i ∧ 65 ≤ x (i+7+1)-x (i+7) := by
  unfold slip at loss
  have cap : DriftCapAt x a b := fun t lo hi ↦ by
    have := seg t (t+1) lo (by omega) hi
    omega
  apply Classical.byContradiction
  intro miss
  have pair (i : Nat) (lo : z ≤ i) (hi : i ≤ z+1) :
      x (i+1)-x i + (x (i+7+1)-x (i+7)) ≤ 320 := by
    have := cap i (by omega) (by omega)
    have := cap (i+7) (by omega) (by omega)
    by_cases h : 65 ≤ x (i+1)-x i
    · have bad : ¬65 ≤ x (i+7+1)-x (i+7) := fun k => miss ⟨i,lo,hi,h,k⟩
      omega
    omega
  have one := pair z (by omega) (by omega)
  have two := pair (z+1) (by omega) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at one two
  have := seg (a+1) z (by omega) (by omega) (by omega)
  have := seg (z+2) (z+7) (by omega) (by omega) (by omega)
  have := seg (z+9) b (by omega) (by omega) (by omega)
  omega

/-- Pair moves 1–3 with moves 8–10. A gain below 65 in each pair would
cost at least 3 × 192 units of slip. -/
private theorem pairedGains {x : Nat → Int} (long : a+11 ≤ b ∨ (a+10 = b ∧ slip x a b ≤ 383)) (loss : slip x a b < 528)
    (seg : ∀ p q, a+1 ≤ p → p ≤ q → q ≤ b → x q - x p ≤ 256*((q:Int)-p)) :
    ∃ i, a+1 ≤ i ∧ i ≤ a+3 ∧ i+7 < b ∧ 65 ≤ x (i+1)-x i ∧ 65 ≤ x (i+7+1)-x (i+7) := by
  rcases long with long | ⟨short,tight⟩
  case inr =>
    obtain ⟨i,lo,hi,first,last⟩ := twoPairs (z := a+1) (by omega) tight seg
    exact ⟨i,lo,by omega,by omega,first,last⟩
  apply Classical.byContradiction
  intro missing
  have pair (i : Nat) (lo : a+1 ≤ i) (hi : i ≤ a+3) (endpt : i+7 < b) :
      x (i+1)-x i + (x (i+7+1)-x (i+7)) ≤ 320 := by
    have := seg i (i+1) lo (by omega) (by omega)
    have := seg (i+7) (i+7+1) (by omega) (by omega) (by omega)
    by_cases h : 65 ≤ x (i+1)-x i
    · have bad : ¬65 ≤ x (i+7+1)-x (i+7) := fun k => missing ⟨i,lo,hi,endpt,h,k⟩
      omega
    omega
  have h1 := pair (a+1) (by omega) (by omega) (by omega)
  have h2 := pair (a+2) (by omega) (by omega) (by omega)
  have h3 := pair (a+3) (by omega) (by omega) (by omega)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h1 h2 h3
  have := seg (a+4) (a+8) (by omega) (by omega) (by omega)
  have := seg (a+11) b (by omega) long (by omega)
  unfold slip at loss
  omega

/-- Only three pairs need consideration. Both gains exceed the
ordinary movement bound even without a preceding rapid move. -/
def DeepPair (x : Nat → Int) (a b i : Nat) :=
  a+1 ≤ i ∧ i ≤ a+3 ∧ i+7 < b ∧ 65 ≤ x (i+1)-x i ∧ 65 ≤ x (i+7+1)-x (i+7) ∧
    RestartGate x a b i (i+7)

theorem deepGate (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (motion : FreezeSearch.MotionPrefix x a b) (right : x (a+1) < 469*256)
    (long : a+11 ≤ b ∨ (a+10 = b ∧ slip x a b ≤ 383)) (loss : slip x a b < 528)
    (margin : 467*256 ≤ x (a+1) - slip x a b) :
    ∃ i, DeepPair x a b i := by
  have time := (Skid.shortlist candidate opening).1
  obtain ⟨v,f,slow,steps⟩ := motion
  rw [show min b (a+17) = b by omega] at steps
  have quiet : ¬ FastFour x v (a+1) b := by
    intro fast
    have := steps.fastCost slow (by omega) fast
    unfold slip at loss
    omega
  have seg (p q : Nat) (lo : a+1 ≤ p) (mid : p ≤ q) (hi : q ≤ b) :=
    steps.interval slow (by omega) quiet lo mid hi
  obtain ⟨i,lo,hi,endpt,first,last⟩ := pairedGains long loss seg
  unfold slip at margin
  have := seg (a+1) (i+1) (by omega) (by omega) (by omega)
  have := seg (i+1) b (by omega) (by omega) (by omega)
  have := seg (a+1) (i+7+1) (by omega) (by omega) (by omega)
  refine ⟨i,lo,hi,endpt,first,last,⟨lo,by omega,by omega,.inl (by omega),by omega,by omega,by omega,?_⟩,
    by omega,by omega,loss,by omega,.inl ⟨by omega,.inl last⟩⟩
  intro t lt le
  have := seg (a+1) (t+1) (by omega) (by omega) (by omega)
  have := seg (t+1) b (by omega) (by omega) (by omega)
  omega

#print axioms deepGate

end Speedrun.Warps.WorldStore
