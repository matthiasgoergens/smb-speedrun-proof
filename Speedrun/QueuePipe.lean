import Speedrun.QueueHistory

namespace Speedrun.Selector.Queue
open NES World11

structure Tick (r : ROM) (m n : RAM) extends Index.TickData r m n where
  player : (before 0x753).toNat ≤ 1
  vine : (before 0x398).toNat ≤ 83
  collision : Graphics.Execution r events before after

structure Opening (r : ROM) (n : Nat) extends Index.OpeningData r n where
  calls : ∀ k < n, Tick r (ram k) (ram (k+1))
  counts : Nat → Counts
  initial : ∀ h : 0 < n, (calls 0 h).before 0x300 = 0 ∧
    ((calls 0 h).before 0x71f).toNat < 8 ∧ counts 0 = empty
  history : ∀ k (h : k+1 < n), Step r (calls k (by omega)).before (counts k)
    (calls (k+1) h).before (counts (k+1))

theorem invariant (code : Code r bg hs pcs) (o : Opening r n) (k : Nat) (h : k < n) :
    Valid (o.calls k h).before (o.counts k) := by
  induction k with
  | zero =>
    obtain ⟨zero,task,eq⟩ := o.initial h
    rw [eq]
    exact fresh zero task
  | succ k ih => exact advance code (ih (by omega)) (o.history k h)

/-- Derive each collision's cursor limit from the previous interrupts
and writer calls. No per-tick cursor bound is supplied in Opening. -/
theorem pipe (setup : Setup.Code r) (movement : MotionCode r)
    (code : Code r bg hs pcs) (o : Opening r n)
    (arrived : atBonusPipe (coord (o.ram n)).toNat) : 368 ≤ n := by
  refine Graphics.pipe setup movement code.graphics ⟨o.toOpeningData,fun k h => ?_⟩ arrived
  let t := o.calls k h
  exact ⟨t.toTickData,t.player,t.vine,cursor (invariant code o k h),t.collision⟩

end Speedrun.Selector.Queue

#print axioms Speedrun.Selector.Queue.pipe
