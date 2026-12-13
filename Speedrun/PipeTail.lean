import Speedrun.PipeReset

namespace Speedrun.Warps.Skid.PipeScroll
open Offsets Selector

/-- Both checks concern the same contact. Entry may use the observed
pipe pixel or the scroll and parser calls that force it. -/
def FullTail (rom : ROM) (x : Nat → Int) (a b n : Nat) :=
  Entry x a b n ∧ ∃ v f air, Recovery.Trace x b 24 v f ∧ TailCalls rom x b v f air

theorem FullTail.price (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (candidate : FourTwo.Contender x a b) (budget : PipeBudget x a b n)
    (finish : b+24 ≤ n-6) (tail : FullTail rom x a b n) :
    lost x b + 640*(576-(n:Int)) + 256*(x n/256-1348) ≤ 13856 := by
  obtain ⟨entry,v,f,air,trace,calls⟩ := tail
  have still := entry.still room short candidate budget
  have recovery := (tailPrice code trace calls).1
  have five : Window x (n-6) 5 stop := fun i h ↦ room.brake i (by omega)
  have brake := charge five
  have := room.room
  rw [show deficit stop 5 = 1536 by decide,show n-6+5=n-1 by omega] at brake
  have rest := mono room.cap finish (by omega)
  unfold lost at brake rest recovery ⊢
  omega

/-- A deep release after a first-wall impact has less than three
pixels of slack. A loss of 608 forces the last possible room tick. -/
theorem FullTail.deep (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (candidate : FourTwo.Contender x a b) (budget : PipeBudget x a b n)
    (opening : Drop.Opening x s) (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (far : 477*256 ≤ x b) (tail : FullTail rom x a b n) :
    slip x a b ≤ 767 ∧
    (608 ≤ slip x a b → a = 200 ∧ n = 576 ∧
      ((b = 212 ∧ x n/256 ≤ 1349) ∨ (b = 213 ∧ x n/256 = 1348 ∧ slip x a b ≤ 671))) := by
  have early := ((schedule candidate opening).2.2 left right).2.2.2.1
  have pre := candidate.2.2.1 s opening
  have impact := candidate.1.1
  have start := room.start
  have pipe := room.pipe
  have travel := mono room.cap (Nat.zero_le n) (Nat.le_refl n)
  have cost := tail.price code room short candidate budget (by unfold lost at travel; omega)
  unfold lost at pre cost
  unfold slip
  by_cases first : a ≤ 199 <;> by_cases late : b ≤ 212 <;> omega

end Speedrun.Warps.Skid.PipeScroll
#print axioms Speedrun.Warps.Skid.PipeScroll.FullTail.deep
