import Speedrun.DeepGate
import Speedrun.PipeTail
import Speedrun.FirstEight

namespace Speedrun.Warps.WorldStore
open Skid FreezeSearch Offsets

/-- At the last room clock and leftmost pipe pixel, require release
at 479. An earlier clock allows 477 and a later pixel allows 478. -/
theorem deepPrice (code : DriftCode rom) (room : Room x n count)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (motion : MotionPrefix x a b) (left : 466*256 ≤ x (a+1)) (right : x (a+1)<469*256)
    (cut : p = (479:Int) ∨ (p = 478 ∧ (n ≤ 575 ∨ 1349 ≤ x n/256)) ∨
      (p = 477 ∧ n ≤ 575))
    (far : p*256 ≤ x b) (budget : PipeBudget x a b n) (short : n ≤ 576)
    (feet : ClearFeet rom) (approach : x (a+1)<468*256 → Approach rom x a)
    (tail : PipeScroll.FullTail rom x a b n) :
    (∃ i, DeepPair x a b i) ∧ slip x a b ≤ 511 ∧
      (464 ≤ slip x a b → a = 200 ∧ (n = 576 ∨ (n = 575 ∧ p = 477)) ∧ (b:Int) = p-266 ∧
        468*256+208 ≤ x (a+1) ∧ x b < p*256+48) := by
  have early := ((schedule candidate opening).2.2 left right).2.2.2.1
  have pre := candidate.2.2.1 s opening
  have impact := candidate.1.1
  have drift := candidate.1.2.1
  have start := room.start
  have pipe := room.pipe
  have travel := mono room.cap (Nat.zero_le n) (Nat.le_refl n)
  have cost := tail.price code.pair.movement room short candidate budget (by unfold lost at travel; omega)
  unfold lost at pre cost
  have long : a+10 ≤ b := by omega
  have loss : slip x a b ≤ 511 := by
    unfold slip
    by_cases small : (b:Int)-a-1 ≤ p-467
    · omega
    by_cases first : a ≤ 199 <;> by_cases len : (b:Int)-a-1 ≤ p-466 <;> omega
  have later : 200 ≤ a := by
    apply Nat.le_of_not_gt
    intro first
    have time := (Skid.shortlist candidate opening).1
    obtain ⟨v,f,slow,steps⟩ := motion
    rw [show min b (a+17) = b by omega] at steps
    have cap : DriftCapAt x a b := fun t lo hi ↦
      (steps.looseMoves slow (by omega) (by omega) (by unfold slip at loss; omega) t lo hi).1
    have := ((approach (by omega)).loss code.pair.movement code.pair.wall feet cap
      (by omega)).2.1 (by omega)
    omega
  have margin : 467*256 ≤ x (a+1) - slip x a b := by
    unfold slip
    by_cases small : (b:Int)-a-1 ≤ p-467 <;> omega
  have len : a+11 ≤ b ∨ (a+10 = b ∧ slip x a b ≤ 383) := by unfold slip; omega
  refine ⟨deepGate candidate opening motion right len (by omega) margin,loss,?_⟩
  unfold slip
  intro large
  by_cases small : (b:Int)-a-1 ≤ p-467 <;> omega

#print axioms deepPrice
end Speedrun.Warps.WorldStore
