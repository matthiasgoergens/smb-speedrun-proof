import Std

namespace Speedrun.NES

/-- Projection of DecTimers to the phase byte and one interval timer. -/
structure IntervalTimer where
  phase : Nat
  count : Nat
  deriving DecidableEq

def IntervalTimer.tick (timer : IntervalTimer) : IntervalTimer :=
  if timer.phase = 0 then ⟨20, timer.count - 1⟩
  else ⟨timer.phase - 1, timer.count⟩

/-- Number of enabled DecTimers calls until the interval timer is zero. -/
def IntervalTimer.wait (timer : IntervalTimer) : Nat :=
  if timer.count = 0 then 0 else timer.phase + 1 + 21 * (timer.count - 1)

theorem IntervalTimer.tick_phase (timer : IntervalTimer) (valid : timer.phase ≤ 20) :
    timer.tick.phase ≤ 20 := by
  unfold tick
  split <;> simp_all <;> omega

theorem IntervalTimer.tick_wait (timer : IntervalTimer) : timer.tick.wait = timer.wait - 1 := by
  rcases timer with ⟨phase, count⟩
  cases count with
  | zero => by_cases h : phase = 0 <;> simp [tick, wait, h]
  | succ count =>
    cases count <;> by_cases h : phase = 0 <;> simp [tick, wait, h] <;> omega

def IntervalTimer.advance (timer : IntervalTimer) : Nat → IntervalTimer
  | 0 => timer
  | n + 1 => timer.tick.advance n

theorem IntervalTimer.advance_wait (timer : IntervalTimer) (n : Nat) :
    (timer.advance n).wait = timer.wait - n := by
  induction n generalizing timer with
  | zero => simp [advance]
  | succ n ih =>
    rw [advance, ih, tick_wait]
    omega

/-- With a continuously enabled clock, an armed six-count timer first expires
after the next rollover and five further 21-tick periods. -/
theorem IntervalTimer.six_expired (phase n : Nat) :
    ((⟨phase, 6⟩ : IntervalTimer).advance n).count = 0 ↔ phase + 106 ≤ n := by
  have zeroWait (timer : IntervalTimer) : timer.count = 0 ↔ timer.wait = 0 := by
    unfold wait
    split <;> simp_all <;> omega
  rw [zeroWait, advance_wait]
  simp [wait]
  omega

end Speedrun.NES

#print axioms Speedrun.NES.IntervalTimer.six_expired
