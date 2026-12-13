import Speedrun.WallSites

namespace Speedrun.Warps.WorldStore
open AnyPercent Skid FreezeSearch Offsets

/-- Keep the existing evidence for other contacts. At the first
wall, a connected replay can now supply impact, drift and recovery.
Only the geometry checks depend on competitiveness. -/
inductive ReplayEvent (rom : Selector.ROM) (x : Nat → Int) (s : Nat → World11.Accel.Frame)
    (n count a b : Nat) : Prop where
  | recorded (hit : x (a+1)-x a ≤ 384) (time : a+2 ≤ b)
      (motion : MotionPrefix x a b) (check : FirstWallCheck rom x s n count a b)
      (trace : Recovery.Trace x b 21 v f)
  | linked (segment : PadMotion.Segment rom x a b k frames driftGuard)
      (near : 466*256 ≤ x (a+1)) (len : 21 ≤ k) (inside : b+k ≤ n)
      (obs : count = 1 → 50 ≤ a → b+21 ≤ n-6 →
        x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 →
        FourTwo.Contender x a b → PipeBudget x a b n →
        PadMotion.WallInputs rom x n a b k (PadMotion.speeds (PadMotion.shiftFrames frames b))
          (PadMotion.Sites.Coverage rom x a frames driftGuard))

inductive ReplaySeries (x : Nat → Int) (event : Nat → Nat → Prop) : Nat → Int → Nat → Prop where
  | start : ReplaySeries x event 50 112 0
  | run (prev : ReplaySeries x event a u c) (later : a ≤ b) (scroll : w ≤ max 112 u) :
      ReplaySeries x event b w c
  | bump (prev : ReplaySeries x event a u c) (hit : event a b)
      (camera : w ≤ u - 1 + x (b+15)/256 - x (a+1)/256) :
      ReplaySeries x event (b+21) w (c+1)

theorem ReplaySeries.project (pads : PadMotion.Code rom) (transit : PadMotion.Transit.Code rom)
    (code : DriftCode rom) (feet : ClearFeet rom) (empty : PadMotion.EmptyFeet rom)
    (sites : PadMotion.Sites.Code rom) (tiles : PadMotion.Sites.Surface rom) (start : x 0 ≤ (40*256 : Int))
    (cap : ∀ i < n, x (i+1) ≤ x i + 640) (pipe : 1348*256 ≤ x n) (early : n ≤ 576)
    (series : ReplaySeries x (ReplayEvent rom x s n count) t lead c) :
    SeriesWith x (fun a b ↦ MotionPrefix x a b ∧ FirstWallCheck rom x s n count a b) t lead c := by
  induction series with
  | start => exact .start
  | run _ later scroll ih => exact .run ih later scroll
  | bump _ event camera ih =>
    cases event with
    | recorded hit time motion check trace => exact .bump ih hit ⟨motion,check⟩ time camera trace
    | linked segment near len inside obs =>
      have bounds := PadMotion.segmentBounds start cap pipe early near segment.duration inside
      obtain ⟨hit,motion,replay⟩ := segment.project pads transit code.pair bounds
      refine (replay.walls transit code.pair).record pads code.pair len ih hit motion segment.duration camera
        ?_
      intro _ one startTime stop cameraBound candidate budget
      have check := obs one startTime stop cameraBound candidate budget
      exact ⟨near,check.right,fun h ↦ segment.approach pads transit code feet empty bounds near
        candidate budget pipe early ((check.approach h).geometry sites tiles code),
        check.last,check.second,check.extra,check.entry⟩

/-- The late-room witness and the global route assumptions are
unchanged. Test the new series for every earlier main-room clock. -/
def ReplayRoom (rom : Selector.ROM) (x : Nat → Int) (n : Nat) :=
  if n ≤ 576 then
    x 0 ≤ 40*256 ∧ Window x 0 50 drop ∧ (∀ i < n, x (i+1) ≤ x i + 640) ∧
    56 ≤ n ∧ Window x (n-6) 6 stop ∧ 1348*256 ≤ x n ∧
    ∃ count s lead, Drop.Opening x s ∧ ReplaySeries x (ReplayEvent rom x s n count) (n-6) lead count ∧
      x n/256 ≤ 1216 + max 112 lead
  else FirstWallRoom rom x n

theorem FirstWallRoom.replay (r : FirstWallRoom rom x n) : ReplayRoom rom x n := by
  unfold ReplayRoom
  split
  · obtain ⟨count,s,opening,room⟩ := r
    obtain ⟨lead,series,scroll⟩ := room.series
    refine ⟨room.start,room.opening,room.cap,room.room,room.brake,room.pipe,
      count,s,lead,opening,?_,scroll⟩
    suffices ∀ t u c, SeriesWith x (fun a b ↦ MotionPrefix x a b ∧ FirstWallCheck rom x s n count a b)
        t u c → ReplaySeries x (ReplayEvent rom x s n count) t u c from this _ _ _ series
    intro t u c path
    induction path with
    | start => exact .start
    | run _ later move ih => exact .run ih later move
    | bump _ hit check time camera trace ih =>
      exact .bump ih (.recorded hit time check.1 check.2 trace) camera
  exact r

theorem ReplayRoom.firstWall (pads : PadMotion.Code rom) (transit : PadMotion.Transit.Code rom)
    (code : DriftCode rom) (feet : ClearFeet rom) (empty : PadMotion.EmptyFeet rom)
    (sites : PadMotion.Sites.Code rom) (tiles : PadMotion.Sites.Surface rom) (r : ReplayRoom rom x n) : FirstWallRoom rom x n := by
  unfold ReplayRoom at r
  split at r
  · rename_i early
    obtain ⟨start,window,cap,size,brake,pipe,count,s,lead,opening,path,scroll⟩ := r
    exact ⟨count,s,opening,start,window,cap,size,
      ⟨lead,path.project pads transit code feet empty sites tiles start cap pipe early,scroll⟩,brake,pipe⟩
  exact r

abbrev ReplayRun (rom : Selector.ROM) := RunWithRoom (ReplayRoom rom)

theorem replayOptimal (ok : Sound step) (one : step 1 4 2816) (four : step 4 8 768)
    (code : DriftCode rom) (feet : ClearFeet rom) (empty : PadMotion.EmptyFeet rom)
    (sites : PadMotion.Sites.Code rom) (tiles : PadMotion.Sites.Surface rom)
    (pads : PadMotion.Code rom) (transit : PadMotion.Transit.Code rom) :
    ReplayRun rom step target [2816,768] 17865 ∧
    ∀ ws es axe, ReplayRun rom step ws es axe → 17865 ≤ axe ∧
      (axe = 17865 → ws = target ∧ (∃ p q, es = [p,q] ∧ 2816 ≤ p ∧ 768 ≤ q) ∧
        ∃ (d : Direct axe), ∃ x main roof,
          ReplayRoom rom x main ∧ CastlePath.Journey .start d.last (CastlePath.itinerary .start) ∧
          ExactSplits d ∧ 577 ≤ main ∧ 475 ≤ roof ∧ main+roof ≤ d.runFour ∧ d.runFour ≤ 1072) :=
  RunWithRoom.optimal ok one four code (fun _ _ r ↦ r.firstWall.replay)
    (fun _ _ r ↦ (r.firstWall pads transit code feet empty sites tiles).recorded code feet)

#print axioms replayOptimal
end Speedrun.Warps.WorldStore
