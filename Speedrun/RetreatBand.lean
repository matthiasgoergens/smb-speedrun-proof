import Speedrun.ResetSpan

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- Only pairs of large resets at least eight moves apart need a
vertical trace. The intervening probes need no collision labels. -/
structure RetreatBand (x v y u : Nat → Int) (l b : Nat) (row : Int) : Prop where
  span : ∀ p q, l ≤ p → p+8 ≤ q → q < b → LargeReset x v p → LargeReset x v q →
    4096*row+1280 ≤ y p ∧ y q < 4096*row+4096 ∧ 0 ≤ u p ∧
    ∀ t, p ≤ t → t < q →
      y t + u t ≤ y (t+1) ∧ min 1024 (u t + 96) ≤ u (t+1)

theorem RetreatBand.tight (band : RetreatBand x v y u l b row)
    (lo : l ≤ p) (gap : p+8 ≤ q) (hi : q < b)
    (first : LargeReset x v p) (last : LargeReset x v q) :
    q = p+8 ∧ 0 ≤ u p ∧ u p ≤ 15 ∧
      4096*row+1280 ≤ y p ∧ y p + 8*u p < 4096*row+1408 := by
  obtain ⟨low,high,down,step⟩ := band.span p q lo gap hi first last
  obtain ⟨bound,_,_,edge⟩ := bandSpan p q (by omega) (Int.le_refl 96) down (by omega) step
  obtain ⟨_,_,_⟩ := edge gap
  omega

/-- A retreat in the side columns cannot be the first drift move.
Its outgoing speed bounds all remaining travel, so it cannot be one
of the last two moves either. -/
theorem BackMove.interior (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (time : b-(a+1) ≤ 15) (budget : slip x a b ≤ 927)
    (clock : 384*((b:Int)-a-1) + slip x a b ≤ 6048)
    (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (lo : a+1 ≤ d) (hi : d < b) (left : 469*256 ≤ x d) (wall : x d < 476*256)
    (back : BackMove x v d) : a+2 ≤ d ∧ d+3 ≤ b ∧ a+11 ≤ b := by
  have drop := (back.net steps start time budget clock lo hi).1
  have pre := steps.average start (by omega : a+1+(d-(a+1)) ≤ b) (by omega)
  rw [show a+1+(d-(a+1)) = d by omega] at pre
  have tail : BurstSteps x v f (d+1) b := fun t l h ↦ steps t (by omega) h
  have post := tail.average back.1 (by omega : d+1+(b-(d+1)) ≤ b) (by omega)
  rw [show d+1+(b-(d+1)) = b by omega] at post
  omega

/-- A retreat with no other missed reset would put two resets at
least nine moves apart. With one miss, only the first two drift
moves can be exceptional, in a specific order. -/
theorem MissWindow.sideBand (win : MissWindow x v a b n d i)
    (band : RetreatBand x v y u (a+1) b row)
    (interior : a+2 ≤ d ∧ d+3 ≤ b ∧ a+11 ≤ b)
    (left : 469*256 ≤ x d) (miss : Miss x v (a+1) b d i) :
    i = 201 ∧ d = 202 ∧ 120000 ≤ x 201 ∧ x 201 < 120064 ∧
    120064 ≤ x 202 ∧ x 202 < 120128 ∧ x 203 < 119904 ∧
    0 ≤ u 203 ∧ u 203 ≤ 15 ∧
    4096*row+1280 ≤ y 203 ∧ y 203 + 8*u 203 < 4096*row+1408 := by
  obtain ⟨ha,hb,_,_,pos,_,_,pair,other,_⟩ := win
  have edge (p q : Nat) (l : a+1 ≤ p) (gap : p+8 ≤ q) (h : q < b)
      (pd : p ≠ d) (pi : p ≠ i) (qd : q ≠ d) (qi : q ≠ i) :=
    band.tight l gap h (other p l (by omega) pd pi).1 (other q (by omega) h qd qi).1
  obtain ⟨lo,hi,ne,_⟩ := miss
  have im : i = 201 := by
    apply Classical.byContradiction
    intro no
    by_cases last : i = 211
    · have := edge 201 210 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      omega
    have := edge 201 211 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    omega
  subst i
  have dm : d = 202 := by
    apply Classical.byContradiction
    intro no
    have := edge 202 211 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    omega
  subst d
  have := edge 203 211 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  simp only [ha,Nat.reduceAdd] at pos pair
  omega

end Speedrun.Warps.Skid
