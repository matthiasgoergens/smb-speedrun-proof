import Std

namespace Speedrun.NES

/-- Projection of DecTimers to the phase byte and one interval timer. -/
structure IntervalTimer where
  phase : Nat
  count : Nat
  deriving DecidableEq

def IntervalTimer.tick (timer : IntervalTimer) (reload : Nat) : IntervalTimer :=
  if timer.phase = 0 then ⟨reload, timer.count - 1⟩
  else ⟨timer.phase - 1, timer.count⟩

/-- Number of enabled DecTimers calls until the interval timer is zero. -/
def IntervalTimer.wait (timer : IntervalTimer) (reload : Nat) : Nat :=
  if timer.count = 0 then 0 else timer.phase + 1 + (reload + 1) * (timer.count - 1)

theorem IntervalTimer.tick_phase (timer : IntervalTimer) (reload : Nat)
    (valid : timer.phase ≤ reload) : (timer.tick reload).phase ≤ reload := by
  unfold tick
  split <;> simp_all <;> omega

theorem IntervalTimer.tick_wait (timer : IntervalTimer) (reload : Nat) :
    (timer.tick reload).wait reload = timer.wait reload - 1 := by
  rcases timer with ⟨phase, count⟩
  cases count with
  | zero => by_cases h : phase = 0 <;> simp [tick, wait, h]
  | succ count =>
    cases count <;> by_cases h : phase = 0 <;>
      simp [tick, wait, h, Nat.mul_succ] <;> omega

def IntervalTimer.advance (timer : IntervalTimer) (reload : Nat) : Nat → IntervalTimer
  | 0 => timer
  | n + 1 => (timer.tick reload).advance reload n

theorem IntervalTimer.advance_wait (timer : IntervalTimer) (reload n : Nat) :
    (timer.advance reload n).wait reload = timer.wait reload - n := by
  induction n generalizing timer with
  | zero => simp [advance]
  | succ n ih =>
    rw [advance, ih, tick_wait]
    omega

/-- With a continuously enabled clock, an armed six-count timer first expires
after the next rollover and five further intervals. -/
theorem IntervalTimer.six_expired (phase reload n : Nat) :
    ((⟨phase, 6⟩ : IntervalTimer).advance reload n).count = 0 ↔
      phase + 1 + (reload + 1) * 5 ≤ n := by
  have zeroWait (timer : IntervalTimer) : timer.count = 0 ↔ timer.wait reload = 0 := by
    unfold wait
    split <;> simp_all <;> omega
  rw [zeroWait, advance_wait]
  simp [wait]
  omega

end Speedrun.NES

#print axioms Speedrun.NES.IntervalTimer.six_expired
