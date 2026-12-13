import Speedrun.QuietRetreat
import Speedrun.RetreatFall
import Speedrun.PipeTail

namespace Speedrun.Warps.Skid
open Offsets

/-- An exact count permits no missed reset. A count one short
permits only one, at an arbitrary location in the interval. -/
theorem resetCount.misses (x v : Nat → Int) (l k : Nat) :
    resetCount x v l k ≤ k ∧
    (∀ i, l ≤ i → i < l+k → ¬ LargeReset x v i → resetCount x v l k < k) ∧
    (∀ i j, l ≤ i → i < j → j < l+k → ¬ LargeReset x v i → ¬ LargeReset x v j →
      resetCount x v l k + 2 ≤ k) := by
  induction k with
  | zero => simp [resetCount]; constructor <;> intros <;> omega
  | succ k ih =>
    rw [resetCount]
    have endCase (i : Nat) (hi : i < l+k.succ) (miss : ¬ LargeReset x v i)
        (hit : LargeReset x v (l+k)) : i < l+k := by
      apply Nat.lt_of_not_ge
      intro late
      exact miss (by rw [show i=l+k by omega]; exact hit)
    refine ⟨by split <;> omega,?_,?_⟩
    · intro i lo hi miss
      split
      · rename_i hit
        have := ih.2.1 i lo (endCase i hi miss hit) miss
        omega
      omega
    intro i j lo ord hi one two
    split
    · rename_i hit
      have := ih.2.2 i j lo ord (endCase j hi two hit) one two
      omega
    have := ih.2.1 i lo (by omega) one
    omega

/-- Cap the number of moves other than the retreat which can
miss a large reset. No vertical or collision evidence is needed. -/
theorem BurstSteps.missing (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (time : b-(a+1) ≤ 15) (quiet : ¬ FastFour x v (a+1) b)
    (lo : a+1 ≤ d) (hi : d < b) (stop : v (d+1) ≤ 255) :
    let p := resetCount x v (a+1) (d-(a+1))
    let q := resetCount x v (d+1) (b-(d+1))
    256 - (x (d+1) - x d) + 192*((b:Int)-a-2-p-q) ≤ slip x a b := by
  have pre := steps.countBound start (by omega : a+1+(d-(a+1)) ≤ b) (by omega) quiet
  rw [show a+1+(d-(a+1))=d by omega] at pre
  have suffixSteps : BurstSteps x v f (d+1) b := fun t l h ↦ steps t (by omega) h
  have suffixQuiet : ¬ FastFour x v (d+1) b := by
    rintro ⟨t,l,h,gain,fast⟩
    exact quiet ⟨t,by omega,h,gain,fast⟩
  have post := suffixSteps.countBound stop (by omega : d+1+(b-(d+1)) ≤ b) (by omega) suffixQuiet
  rw [show d+1+(b-(d+1))=b by omega] at post
  unfold slip
  dsimp only
  omega

def Miss (x v : Nat → Int) (l b d i : Nat) :=
  l ≤ i ∧ i < b ∧ i ≠ d ∧ ¬ LargeReset x v i

theorem BackMove.pattern (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (time : b-(a+1) ≤ 15) (budget : slip x a b ≤ 767)
    (clock : 384*((b:Int)-a-1) + slip x a b ≤ 6048)
    (lo : a+1 ≤ d) (hi : d < b) (back : BackMove x v d)
    (miss : Miss x v (a+1) b d i) :
    672 ≤ slip x a b ∧ ∀ j, Miss x v (a+1) b d j → j = i := by
  obtain ⟨drop,slow⟩ := back.net steps start time (by omega) clock lo hi
  have quiet := steps.retreatQuiet start time (by omega) lo hi back.1 drop
  have loss := steps.missing start time quiet lo hi back.1
  dsimp only at loss
  obtain ⟨le,one,two⟩ := resetCount.misses x v (a+1) (d-(a+1))
  obtain ⟨ge,three,four⟩ := resetCount.misses x v (d+1) (b-(d+1))
  obtain ⟨first,last,diff,absent⟩ := miss
  have retreat := back.2
  constructor
  · by_cases early : i < d
    · have := one i first (by omega) absent
      omega
    have := three i (by omega) (by omega) absent
    omega
  rintro j ⟨l,h,ne,gap⟩
  have unique (r s : Nat) (startR : a+1 ≤ r) (order : r < s) (endS : s < b)
      (rNe : r ≠ d) (sNe : s ≠ d) (rm : ¬ LargeReset x v r) (sm : ¬ LargeReset x v s) :
      False := by
    by_cases early : s < d
    · have := two r s startR order (by omega) rm sm
      omega
    by_cases late : d < r
    · have := four r s late order (by omega) rm sm
      omega
    have := one r startR (by omega) rm
    have := three s (by omega) (by omega) sm
    omega
  rcases Nat.lt_trichotomy j i with h | h | h
  · exact (unique j i l h last ne diff gap absent).elim
  · exact h
  · exact (unique i j first h (by omega) diff ne absent gap).elim

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BackMove.pattern
