import Speedrun.IntervalTimer

namespace Speedrun.NES

/-- The ordinary end-of-level sequence after arming the star-flag interval timer. -/
inductive FlagExit where
  | waiting (timer : IntervalTimer)
  | ready
  | loaded
  deriving DecidableEq

/-- One frame of the projected sequence. A stalled timer, a pending music event,
or a skipped game update can only delay the ordinary transition. -/
def FlagExit.tick (state : FlagExit) (reload : Nat) (timersEnabled update musicDone : Bool) :
    FlagExit :=
  match state with
  | .waiting timer =>
    let timer := if timersEnabled then timer.tick reload else timer
    if update && musicDone && timer.count == 0 then .ready else .waiting timer
  | .ready => if update then .loaded else .ready
  | .loaded => .loaded

def FlagExit.remaining (state : FlagExit) (reload : Nat) : Nat :=
  match state with
  | .waiting timer => max 1 (timer.wait reload) + 1
  | .ready => 1
  | .loaded => 0

theorem IntervalTimer.wait_eq_zero (timer : IntervalTimer) (reload : Nat)
    (expired : timer.count = 0) : timer.wait reload = 0 := by
  simp [IntervalTimer.wait, expired]

theorem FlagExit.tick_remaining (state : FlagExit) (reload : Nat)
    (timersEnabled update musicDone : Bool) :
    state.remaining reload ≤ (state.tick reload timersEnabled update musicDone).remaining reload
      + 1 := by
  cases state with
  | ready => cases update <;> simp [tick, remaining]
  | loaded => simp [tick, remaining]
  | waiting timer =>
    let nextTimer := if timersEnabled then timer.tick reload else timer
    have bound : timer.wait reload ≤ nextTimer.wait reload + 1 := by
      cases timersEnabled <;> simp [nextTimer, IntervalTimer.tick_wait] <;> omega
    change max 1 (timer.wait reload) + 1 ≤
      (if update && musicDone && nextTimer.count == 0 then ready else waiting nextTimer).remaining reload + 1
    split
    next released =>
      simp only [Bool.and_eq_true, beq_iff_eq] at released
      have zero := nextTimer.wait_eq_zero reload released.2
      simp only [remaining]
      omega
    next =>
      simp only [remaining]
      omega

end Speedrun.NES

#print axioms Speedrun.NES.FlagExit.tick_remaining
