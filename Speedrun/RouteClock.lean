import Speedrun.Runs
import Speedrun.Transfer
import Speedrun.FlagExit
import Speedrun.DashWitness

namespace Speedrun.World11.Route

/-- Outstanding wait immediately before RunGameTimer, plus the count
of display decrements in the current room. A new room starts at zero. -/
structure Display where
  wait : Nat
  spent : Nat

/-- One enabled tick. Charge only when the game runs the display routine
and the wait has expired. A reload of 24 becomes 23 before the next call. -/
def Display.tick (s : Display) (eligible : Bool) : Display :=
  if eligible && s.wait == 0 then ⟨23, s.spent + 1⟩ else ⟨s.wait - 1, s.spent⟩

def Room (ticks spent : Nat) : Prop :=
  ∃ final : Display, Runs (fun s t => ∃ eligible, s.tick eligible = t)
    ticks ⟨0, 0⟩ final ∧ final.spent = spent

def drops (ticks : Nat) : Nat := (ticks + 23) / 24

theorem room_drops (h : Room n spent) : spent ≤ drops n := by
  obtain ⟨final, run, rfl⟩ := h
  have bound : 24 * final.spent ≤ n + final.wait ∧ final.wait ≤ 23 := by
    generalize init : (⟨0, 0⟩ : Display) = start at run
    induction run with
    | zero s => subst s; simp
    | tick _ step ih =>
      obtain ⟨eligible, rfl⟩ := step
      have prev := ih init
      unfold Display.tick
      split
      · rename_i paid
        simp at paid
        simp only
        omega
      · simp only
        omega
  unfold drops
  omega

/-- After converting the remaining stage timer to points, waiting for
a display decrement can at most pay for the extra tick it took. -/
def cost (ticks : Nat) : Nat := ticks - drops ticks

theorem cost_mono {m n : Nat} (h : m ≤ n) : cost m ≤ cost n := by
  unfold cost drops
  omega

/-- Clock at the end of an emulator frame. Count enabled timer updates
from QuickNES frame 194. Pauses and load lag leave this count unchanged. -/
structure Clock where
  active : Nat
  phase : Nat

def Clock.next (s t : Clock) : Prop :=
  t = s ∨ t = ⟨s.active + 1, if s.phase = 0 then 20 else s.phase - 1⟩

theorem phase_grid (run : Runs Clock.next elapsed ⟨0, 1⟩ finish) :
    (finish.active + finish.phase) % 21 = 1 ∧ finish.phase ≤ 20 ∧
      finish.active ≤ elapsed := by
  generalize init : (⟨0, 1⟩ : Clock) = start at run
  induction run with
  | zero s => subst s; decide
  | tick _ step ih =>
    have prev := ih init
    rcases step with rfl | rfl
    · omega
    · simp only
      split <;> omega

/-- Normal star-flag route. At arming the star timer is six. This
includes delayed music, extra stalls and late game updates. -/
structure Exit (active stalls load : Nat) : Prop where
  runs : ∃ phase post,
    Runs Clock.next (active + stalls) ⟨0, 1⟩ ⟨active, phase⟩ ∧
    Runs (fun s t : NES.FlagExit =>
      ∃ enabled update music, s.tick 20 enabled update music = t)
      post (.waiting ⟨phase, 6⟩) .loaded ∧
    load = 194 + active + stalls + post

theorem deadlines (exit : Exit active stalls load) (earlier : load < 1942) :
    active ≤ 1639 ∧ (2 ≤ stalls → active ≤ 1618) := by
  obtain ⟨phase, post, pre, tail, rfl⟩ := exit.runs
  have grid := phase_grid pre
  have delay := tail.potential (fun s => s.remaining 20) (by
    intro s t step
    obtain ⟨e, u, m, rfl⟩ := step
    exact s.tick_remaining 20 e u m)
  simp only at grid
  simp [NES.FlagExit.remaining, NES.IntervalTimer.wait] at delay
  omega

end Speedrun.World11.Route

#print axioms Speedrun.World11.Route.room_drops
#print axioms Speedrun.World11.Route.deadlines

namespace Speedrun.World11.Route

/-- Charge one detection tick after conversion and 32 flag-raising
ticks. Allow the castle walk and slide to cost zero on the surface. -/
theorem surface_no_improvement (path : Nat → Dash.Sample)
    (start : (path 0).x ≤ 10240) (rest : (path 0).v ≤ 0)
    (steps : ∀ k < n, Dash.Step k (path k) (path (k+1)))
    (approach : 3152 * 256 ≤ (path n).x)
    (timer : Room n spent)
    (sequence : n + (401 - spent) + 33 ≤ active)
    (exit : Exit active stalls load) : 1942 ≤ load := by
  have long := Dash.pipe_bound path n start rest steps (by omega)
  have distance := (Dash.bound path n start rest steps).1
  have tail := Dash.tail (n - 32)
  rw [show 32 + (n - 32) = n by omega] at tail
  have charge := room_drops timer
  unfold drops at charge
  by_cases faster : load < 1942
  · have limit := (deadlines exit faster).1
    omega
  · omega

/-- Three normal rooms. Each length counts from first control to the
transition, including the timer check on first control and excluding
the exit tick. Transfer costs are enabled ticks only. -/
structure PipeRoute (first bonus last walk load : Nat) : Prop where
  opening : Dash.Arrival first
  timing : ∃ a b c active stalls down across lagDown lagAcross,
    Room first a ∧ Room bonus b ∧ Room last c ∧
    Transfer.Leg .down down lagDown ∧ Transfer.Leg .across across lagAcross ∧
    first + down + bonus + across + last + walk + (401 - (a + b + c)) + 33 ≤ active ∧
    lagDown + lagAcross ≤ stalls ∧ Exit active stalls load

/-- Any improvement must pay for all three rooms together. The walk
includes sliding and ends when the conversion task becomes active. -/
theorem earlier_budget (route : PipeRoute first bonus last walk load)
    (earlier : load < 1942) :
    cost first + cost bonus + cost last + walk ≤ 813 ∧
    cost bonus + cost last + walk ≤ 461 := by
  obtain ⟨a, b, c, active, stalls, down, across, ld, la, h₁, h₂, h₃,
    descending, returning, seq, lag, exit⟩ := route.timing
  have hd := Transfer.leg_time descending
  have hs := Transfer.leg_time returning
  simp [Transfer.cost, Transfer.areaTime] at hd hs
  have limit := (deadlines exit earlier).2 (by omega)
  have da := room_drops h₁
  have db := room_drops h₂
  have dc := room_drops h₃
  have start := cost_mono (Dash.pipe_optimal.2 first route.opening)
  unfold cost drops at *
  omega

theorem earlier_final_room (route : PipeRoute first bonus last walk load)
    (earlier : load < 1942) (underground : 111 ≤ bonus) :
    cost last + walk ≤ 355 ∧ (126 ≤ walk → last ≤ 239) ∧
    (126 ≤ walk → 368 < first → last ≤ 238) := by
  have budget := earlier_budget route earlier
  have undergroundCost := cost_mono underground
  unfold cost drops at *
  omega

end Speedrun.World11.Route

#print axioms Speedrun.World11.Route.surface_no_improvement
#print axioms Speedrun.World11.Route.earlier_final_room
