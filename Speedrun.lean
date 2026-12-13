import Speedrun.PageHistory
import Speedrun.FallWitness
import Speedrun.GapWrites
import Speedrun.FloorSave
import Speedrun.IndirectPointer
import Speedrun.CastleRender
import Speedrun.AirPad
import Speedrun.WallCredit
import Speedrun.RisingForce
import Speedrun.RisingCoin
import Speedrun.CoastColumns
import Speedrun.CoastSide
import Speedrun.CoastGravity
import Speedrun.CoastFloor
import Speedrun.CoastCeiling
import Speedrun.CoastHeight
import Speedrun.CoastCoin
import Speedrun.TurnBack
import Speedrun.WorldWrites
import Speedrun.Lookahead
import Speedrun.Detour
import Speedrun.ClearCPU
import Speedrun.RaisedCells
import Speedrun.AutoCode
import Speedrun.DecTimers
import Speedrun.DrawClock
import Speedrun.RaisedLanding
import Speedrun.RaisedModes
import Speedrun.RaisedAscent
import Speedrun.RewindPage
import Speedrun.ObjectPage
import Speedrun.PairPage
import Speedrun.EnemyExit
import Speedrun.TriggerTrace
import Speedrun.WarpCursor
import Speedrun.WarpSpawn
import Speedrun.WarpRooms
import Speedrun.Foot
import Speedrun.WarpMeter
import Speedrun.ThirdLoop
import Speedrun.SweepClock
import Speedrun.ScreenSetup
import Speedrun.FishLife
import Speedrun.CastleMeter
import Speedrun.CastleUncapped
import Speedrun.AxeTile
import Speedrun.ScrollFrame
import Speedrun.FirstHop
import Speedrun.Front
import Speedrun.TimerWrites
import Speedrun.LastInput
import Speedrun.Chronology
import Speedrun.Snapshot
import Speedrun.WorldStore
import Speedrun.AnyPercent
import Speedrun.FourTwo
import Speedrun.PipeWindow
import Speedrun.Warpless
import Speedrun.Tunnel
import Speedrun.Warps
import Speedrun.WholeRun
import Speedrun.FlagWitness
import Speedrun.WarpRoute
import Speedrun.QueuePipe
import Speedrun.Palette
import Speedrun.AreaStreak
import Speedrun.QueueReset
import Speedrun.GraphicsPath
import Speedrun.ScorePipe
import Speedrun.IndexPipe
import Speedrun.IndexCap
import Speedrun.Buffer
import Speedrun.BlockWrites
import Speedrun.HeadDispatch
import Speedrun.Helper
import Speedrun.Impede
import Speedrun.SkidJump
import Speedrun.DriftLanding
import Speedrun.InterruptedRooms
import Speedrun.OpenFourExample
import Speedrun.SearchRun
import Speedrun.GlobalClocks
import Speedrun.ContactTie
import Speedrun.RetreatFlight
import Speedrun.ApproachWall
import Speedrun.RetreatForce
import Speedrun.NineDrift
import Speedrun.RecordedRun
import Speedrun.FirstEight
import Speedrun.FirstWallRun
import Speedrun.RecoveryBoundary
import Speedrun.RawRecovery
import Speedrun.PadTrace
import Speedrun.WallRecovery
import Speedrun.BackgroundRecovery
import Speedrun.RecoveryScroll
import Speedrun.TransitWitness
import Speedrun.LinkedRecovery
import Speedrun.DriftReplay
import Speedrun.ReplayRun
import Speedrun.SecondSpan
import Speedrun.RoutePrices
import Speedrun.SearchRetries
import Speedrun.RestartWindow
import Speedrun.TerminalFlight
import Speedrun.DriftPause
import Speedrun.FlightWitness
import Speedrun.LaunchBound
import Speedrun.SelectorChain
import Speedrun.NormalRoute
import Speedrun.Runs
import Speedrun.ReturnWitness
import Speedrun.RouteWitness
import Std
import Speedrun.DashWitness
import Speedrun.OpeningJump
import Speedrun.AccelCutoff
import Speedrun.Controller
import Speedrun.World11
import Speedrun.IntervalTimer
import Speedrun.FlagExit
import Speedrun.Friction

namespace Speedrun

/-- Every concrete step must be represented, including steps that make no game progress. -/
theorem Runs.project {step : State → State → Prop} {abstract : Abstract → Abstract → Prop}
    (project : State → Abstract)
    (sound : ∀ ⦃s t⦄, step s t → abstract (project s) (project t))
    (run : Runs step n s t) : Runs abstract n (project s) (project t) := by
  induction run with
  | zero s => exact .zero _
  | tick _ edge ih => exact .tick ih (sound edge)

/-- A replay meeting a certified lower bound minimises ticks from its start state. -/
theorem replay_optimal {step : State → State → Prop} {abstract : Abstract → Abstract → Prop}
    (goal : State → Prop) (project : State → Abstract) (remaining : Abstract → Nat)
    (sound : ∀ ⦃s t⦄, step s t → abstract (project s) (project t))
    (decrease : ∀ ⦃s t⦄, abstract s t → remaining s ≤ remaining t + 1)
    (finish : ∀ ⦃s⦄, goal s → remaining (project s) = 0)
    (lower : time ≤ remaining (project start))
    (replay : Runs step time start endpoint) (replayGoal : goal endpoint) :
    (∃ s, Runs step time start s ∧ goal s) ∧
      ∀ n s, Runs step n start s → goal s → time ≤ n := by
  refine ⟨⟨endpoint, replay, replayGoal⟩, ?_⟩
  intro n s run complete
  have bound := (run.project project sound).potential remaining decrease
  rw [finish complete, Nat.zero_add] at bound
  exact Nat.le_trans lower bound

end Speedrun

#print axioms Speedrun.replay_optimal

namespace Speedrun

/-- Each layer covers the states at its tick. It may include extra states. -/
def checkLayers [BEq State] (successors : State → List State) (goal : State → Bool)
    (layer : List State) (rest : List (List State)) : Bool :=
  layer.all (fun s ↦ !goal s) &&
    match rest with
    | [] => true
    | next :: later =>
      layer.all (fun s ↦ (successors s).all next.contains) &&
        checkLayers successors goal next later

theorem checkLayers_sound [BEq State] [LawfulBEq State]
    {step : State → State → Prop} (successors : State → List State) (goal : State → Bool)
    (covers : ∀ ⦃s t⦄, step s t → t ∈ successors s)
    {layer : List State} {rest : List (List State)}
    (checked : checkLayers successors goal layer rest = true)
    (startIn : start ∈ layer) (run : Runs step n start endpoint)
    (deadline : n ≤ rest.length) : goal endpoint = false := by
  induction rest generalizing layer start n with
  | nil =>
    have : n = 0 := by simpa using deadline
    subst n
    cases run
    simp only [checkLayers, Bool.and_true, List.all_eq_true, Bool.not_eq_true'] at checked
    exact checked _ startIn
  | cons next later ih =>
    simp only [checkLayers, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.contains_iff_mem] at checked
    cases n with
    | zero =>
      cases run
      exact checked.1 _ startIn
    | succ k =>
      obtain ⟨u, first, tail⟩ := run.uncons
      exact ih checked.2.2 (checked.2.1 _ startIn _ (covers first)) tail (by simpa using deadline)

end Speedrun

-- A two-tick chain. The earlier deadline succeeds and the actual finish is detected.
example : Speedrun.checkLayers (fun (s : Nat) => [s + 1]) (· == 2) [0] [[1]] = true := by
  decide

example : Speedrun.checkLayers (fun (s : Nat) => [s + 1]) (· == 2) [0] [[1], [2]] = false := by
  decide

example : Speedrun.checkLayers (fun (s : Nat) => [s + 1]) (· == 2) [0] [[]] = false := by
  decide

#print axioms Speedrun.checkLayers_sound

namespace Speedrun

/-- For a fixed clock offset, round a readiness tick up to the next 21-tick boundary.
The ROM-level transition must establish which event counts as readiness and the offset. -/
def exitTick (offset ready : Nat) : Nat :=
  ((offset + ready + 20) / 21) * 21 - offset

theorem exitTick_mono (offset : Nat) {a b : Nat} (order : a ≤ b) :
    exitTick offset a ≤ exitTick offset b := by
  unfold exitTick
  omega

theorem ready_le_exitTick (offset ready : Nat) : ready ≤ exitTick offset ready := by
  unfold exitTick
  omega

/-- At a boundary itself the rounding adds no wait. -/
theorem exitTick_at_boundary (offset ready : Nat) (boundary : (offset + ready) % 21 = 0) :
    exitTick offset ready = ready := by
  unfold exitTick
  omega

/-- A lower bound at the start of a clock bucket prices out the whole earlier bucket. -/
theorem exitTick_eq_of_between (offset : Nat) {lower ready upper : Nat}
    (lo : lower ≤ ready) (hi : ready ≤ upper)
    (same : exitTick offset lower = exitTick offset upper) :
    exitTick offset ready = exitTick offset upper := by
  have lowerBound := exitTick_mono offset lo
  have upperBound := exitTick_mono offset hi
  omega

/-- Transfer optimality from any optimal witness to a replay with the same measured time. -/
theorem equal_time_replay_optimal {step : State → State → Prop} (goal : State → Prop)
    (lower : ∀ n s, Runs step n start s → goal s → witnessTime ≤ n)
    (same : replayTime = witnessTime)
    (replay : Runs step replayTime start endpoint) (replayGoal : goal endpoint) :
    (∃ s, Runs step replayTime start s ∧ goal s) ∧
      ∀ n s, Runs step n start s → goal s → replayTime ≤ n := by
  subst replayTime
  exact ⟨⟨endpoint, replay, replayGoal⟩, lower⟩

-- The first and last readiness ticks in one bucket, and their adjacent buckets.
example : List.map (exitTick 3) [18, 19, 39, 40] = [18, 39, 39, 60] := by decide

end Speedrun

#print axioms Speedrun.exitTick_eq_of_between
#print axioms Speedrun.equal_time_replay_optimal

namespace Speedrun

/-- For a full boundary at least 21 ticks from the start, the prior boundary is
the last readiness tick that can improve the witness. -/
theorem beats_exitTick_iff {offset ready witness : Nat} (full : 21 ≤ witness)
    (boundary : (offset + witness) % 21 = 0) :
    exitTick offset ready < witness ↔ ready ≤ witness - 21 := by
  unfold exitTick
  omega

end Speedrun

namespace Speedrun

/-- Check only the successors that can still meet the deadline under the potential. -/
def checkPrunedLayers [BEq State] (successors : State → List State) (goal : State → Bool)
    (remaining : State → Nat) (layer : List State) (rest : List (List State)) : Bool :=
  layer.all (fun s ↦ !goal s) &&
    match rest with
    | [] => true
    | next :: later =>
      layer.all (fun s ↦
        ((successors s).filter (fun t ↦ remaining t ≤ later.length)).all next.contains) &&
        checkPrunedLayers successors goal remaining next later

theorem checkPrunedLayers_sound [BEq State] [LawfulBEq State]
    {step : State → State → Prop} (successors : State → List State) (goal : State → Bool)
    (remaining : State → Nat)
    (covers : ∀ ⦃s t⦄, step s t → t ∈ successors s)
    (decrease : ∀ ⦃s t⦄, step s t → remaining s ≤ remaining t + 1)
    (finish : ∀ ⦃s⦄, goal s = true → remaining s = 0)
    {layer : List State} {rest : List (List State)}
    (checked : checkPrunedLayers successors goal remaining layer rest = true)
    (startIn : start ∈ layer) (run : Runs step n start endpoint)
    (deadline : n ≤ rest.length) : goal endpoint = false := by
  have neg : goal endpoint ≠ true → goal endpoint = false := by
    cases goal endpoint <;> simp
  apply neg
  intro goalReached
  have endRemaining := finish goalReached
  induction rest generalizing layer start n with
  | nil =>
    have : n = 0 := by simpa using deadline
    subst n
    cases run
    simp only [checkPrunedLayers, Bool.and_true, List.all_eq_true, Bool.not_eq_true'] at checked
    exact Bool.noConfusion ((checked _ startIn).symm.trans goalReached)
  | cons next later ih =>
    simp only [checkPrunedLayers, Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true',
      List.contains_iff_mem, List.mem_filter, decide_eq_true_eq] at checked
    cases n with
    | zero =>
      cases run
      exact Bool.noConfusion ((checked.1 _ startIn).symm.trans goalReached)
    | succ k =>
      obtain ⟨u, first, tail⟩ := run.uncons
      have left : k ≤ later.length := by simpa using deadline
      have bound := tail.potential remaining decrease
      rw [endRemaining, Nat.zero_add] at bound
      exact ih checked.2.2 (checked.2.1 _ startIn _ ⟨covers first, Nat.le_trans bound left⟩) tail left

end Speedrun

#print axioms Speedrun.checkPrunedLayers_sound

-- The two-tick chain can be discarded at a one-tick deadline.
example : Speedrun.checkPrunedLayers (fun (s : Nat) => [s + 1]) (· == 2) (2 - ·)
    [0] [[]] = true := by decide

-- With two ticks left, the same omission would lose a feasible successor.
example : Speedrun.checkPrunedLayers (fun (s : Nat) => [s + 1]) (· == 2) (2 - ·)
    [0] [[], []] = false := by decide

namespace Speedrun

/-- Upper-bound forward displacement using a table of bounds for a reduced
motion state. We require only local inequalities, so a table generated by
another program need not be trusted. Negative displacements are permitted. -/
theorem Runs.displacement {step : State → State → Prop}
    (position : State → Int) (classify : State → Motion)
    (maxGain : Nat → Motion → Int)
    (base : ∀ c, 0 ≤ maxGain 0 c)
    (advance : ∀ k ⦃s t⦄, step s t →
      position t - position s + maxGain k (classify t) ≤ maxGain (k + 1) (classify s))
    (run : Runs step n start endpoint) :
    position endpoint - position start ≤ maxGain n (classify start) := by
  induction n generalizing start with
  | zero =>
    cases run
    simpa using base (classify endpoint)
  | succ k ih =>
    obtain ⟨u, first, tail⟩ := run.uncons
    have later := ih tail
    have earlier := advance k first
    omega

/-- A bound for exactly the remaining number of steps also covers earlier
arrival if the motion abstraction permits waiting at its endpoint. -/
theorem Runs.pad {step : State → State → Prop} (run : Runs step n start endpoint)
    (idle : step endpoint endpoint) {deadline : Nat} (within : n ≤ deadline) :
    Runs step deadline start endpoint := by
  induction deadline with
  | zero =>
    have : n = 0 := by omega
    simpa [this] using run
  | succ k ih =>
    by_cases atDeadline : n = k + 1
    · simpa [atDeadline] using run
    · exact .tick (ih (by omega)) idle

end Speedrun

#print axioms Speedrun.Runs.displacement

namespace Speedrun.World11

/-- All projected PAL post-arm paths, including paths with stalled timers,
require an early arm to improve the reference load on the observed clock grid. -/
theorem early_arm_of_earlier_pal_load (arm phase elapsed : Nat) (valid : phase ≤ 17)
    (grid : (arm + phase) % 18 = 10)
    (run : Runs (fun s t : NES.FlagExit ↦
      ∃ enabled update musicDone, s.tick 17 enabled update musicDone = t)
      elapsed (.waiting ⟨phase, 6⟩) .loaded)
    (earlier : arm + elapsed < 1596) : arm ≤ 1486 := by
  have cost := run.potential (fun state ↦ state.remaining 17) (by
    intro s t edge
    obtain ⟨enabled, update, musicDone, rfl⟩ := edge
    exact s.tick_remaining 17 enabled update musicDone)
  simp [NES.FlagExit.remaining, NES.IntervalTimer.wait] at cost
  exact (beats_pal_reference_load_iff arm phase valid grid).mp (by omega)

end Speedrun.World11

#print axioms Speedrun.World11.early_arm_of_earlier_pal_load

namespace Speedrun.World11

/-- The surface route misses the previous NTSC bus even if it acquires
full running speed instantly and spends zero frames on the castle walk.
The premises describe the unwrapped net displacement and countdown,
which still need to be shown for ROM paths staying on the surface. -/
theorem surface_misses_ntsc_deadline {step : State → State → Prop}
    (position : State → Int)
    (stepCap : ∀ ⦃s t⦄, step s t → position t - position s ≤ 640)
    (run : Runs step (pole - 194) start atPole)
    (startPos : position start ≤ 40 * 256) (polePos : 3158 * 256 ≤ position atPole)
    (started : 194 ≤ pole)
    (countdown : pole + (400 - (pole - 194 + 1) / 24) + 32 ≤ arm) :
    1814 < arm := by
  have displacement := run.displacement position (fun _ ↦ ()) (fun n _ ↦ 640 * (n : Int))
    (by simp) (by
      intro k s t edge
      have bound := stepCap edge
      omega)
  have travel : (3158 - 40) * 256 ≤ (pole - 194) * 640 := by omega
  have armBound := surface_arm_lower_bound pole arm started travel countdown
  omega

end Speedrun.World11

#print axioms Speedrun.World11.surface_misses_ntsc_deadline

namespace Speedrun.World11
open NES

structure Runner where
  x : Int
  v : Velocity

/-- Relaxed NTSC control. Skip friction freely or choose any table and
direction mask. Integrate once or stall. Allow a single wall correction
and an optional speed reset that may retain any fractional force. -/
def Control (s t : Runner) : Prop :=
  ∃ w : Velocity,
    (w = s.v ∨ ∃ mode fast intro turn mask,
      w = s.v.friction (physics false mode fast intro turn) mask) ∧
    (t.v = w ∨ t.v.speed = 0) ∧
    (t.x - s.x ≤ max 0 (16 * signedByte w.speed) ∨
      (signedByte w.speed ≤ 0 ∧ t.x - s.x ≤ 256))

def reachX : Nat → Int
  | 0 => 40 * 256
  | n + 1 => reachX n + max 256 (min 640 (16 * (456 * (n + 1 : Int) / 256)))

theorem control_reach (run : Runs Control n start finish) (opening : start.x ≤ 40 * 256)
    (rest : start.v.speed = 0) (force : start.v.force = 0) :
    finish.v.bounded false ∧ finish.v.units ≤ 456 * (n : Int) ∧ finish.x ≤ reachX n := by
  induction run with
  | zero =>
    simp [Velocity.bounded, speedLimit, Velocity.units, rest, force, signedByte, reachX]
    exact opening
  | @tick k s t u _ edge ih =>
    obtain ⟨h, speed, pos⟩ := ih opening rest force
    obtain ⟨w, update, reset, move⟩ := edge
    have hw : w.bounded false ∧ w.units ≤ 456 * ((k : Int) + 1) := by
      rcases update with rfl | ⟨m, f, i, d, mask, rfl⟩
      · exact ⟨h, by omega⟩
      · have gain := t.v.friction_gain m f i d mask h
        exact ⟨t.v.friction_bounded false m f i d mask h, by omega⟩
    have cap := hw.1.2
    have packed := hw.2
    simp only [speedLimit, Bool.false_eq_true, ↓reduceIte, Velocity.units] at cap packed
    have distance : u.x ≤ reachX (k + 1) := by
      rw [reachX]
      omega
    refine ⟨?_, ?_, distance⟩
    · rcases reset with eq | eq
      · exact eq ▸ hw.1
      · simp [Velocity.bounded, eq, signedByte, speedLimit]
    · rcases reset with eq | eq
      · rw [eq]
        omega
      · simp [Velocity.units, eq, signedByte]
        omega

end Speedrun.World11

namespace Speedrun.World11

theorem reachX_tail (k : Nat) : reachX (22 + k) = 18368 + 640 * (k : Int) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc, reachX, ih]
    omega

theorem control_distance (run : Runs Control n start finish) (opening : start.x ≤ 40 * 256)
    (rest : start.v.speed = 0) (force : start.v.force = 0)
    (far : 18368 < finish.x) : finish.x ≤ 18368 + 640 * ((n : Int) - 22) := by
  have bound := (control_reach run opening rest force).2.2
  by_cases short : n ≤ 22
  · have idle : Control finish finish :=
      ⟨finish.v, .inl rfl, .inl rfl, .inl (by omega)⟩
    have early := (control_reach (run.pad idle short) opening rest force).2.2
    have cutoff : reachX 22 = 18368 := by decide
    omega
  · have tail := reachX_tail (n - 22)
    rw [show 22 + (n - 22) = n by omega] at tail
    omega

theorem control_pipe_bound (run : Runs Control n start finish) (opening : start.x ≤ 40 * 256)
    (rest : start.v.speed = 0) (force : start.v.force = 0)
    (pipe : atBonusPipe finish.x.toNat) : 360 ≤ n := by
  obtain ⟨lo, _⟩ := (atBonusPipe_iff _).mp pipe
  have distance := control_distance run opening rest force (by omega)
  omega

end Speedrun.World11

#print axioms Speedrun.World11.control_pipe_bound

namespace Speedrun.World11

theorem control_surface_bound (run : Runs Control (pole - 194) start finish)
    (opening : start.x ≤ 40 * 256) (rest : start.v.speed = 0) (force : start.v.force = 0)
    (atPole : 3158 * 256 ≤ finish.x)
    (countdown : pole + (400 - (pole - 194 + 1) / 24) + 32 ≤ arm) :
    1831 ≤ arm := by
  have distance := control_distance run opening rest force (by omega)
  omega

end Speedrun.World11

#print axioms Speedrun.World11.control_surface_bound
