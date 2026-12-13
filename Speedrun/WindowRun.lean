import Speedrun.FinalTrace

namespace Speedrun.Warps.WorldStore
open AnyPercent Skid FreezeSearch

/-- The first-wall branch uses local probes, recovery and a single
selected pair at the final clocks. The original recorded evidence
remains available at any impact location. -/
def LateCheck (rom : Selector.ROM) (x : Nat → Int) (s : Nat → World11.Accel.Frame)
    (n count a b : Nat) :=
  n ≤ 576 → count = 1 → 575 + (x n/256-1348) ≤ (n:Int) →
    50 ≤ a → b+21 ≤ n-6 → x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 →
    FourTwo.Contender x a b → PipeBudget x a b n →
    BumpEvidence rom x s n a b ∨
    (466*256 ≤ x (a+1) ∧ x (a+1)<469*256 ∧
      (x (a+1)<468*256 → Approach rom x a) ∧ PipeScroll.FullTail rom x a b n ∧
      EightOnly rom x n a b ∧ PairCheck rom x a b ∧
      (Shallow x n a b → SmallLoss rom x a b ∧
        (464 ≤ slip x a b → SecondCheck rom x b) ∧
        (FinalWindow x n a b → LastCheck rom x a b)))

def WindowRoom (rom : Selector.ROM) (x : Nat → Int) (n : Nat) :=
  ∃ count s, Drop.Opening x s ∧ RoomWith x
    (fun a b ↦ MotionPrefix x a b ∧ SecondSpan rom x s n a b ∧
      LateCheck rom x s n count a b) n count

theorem WindowRoom.recorded (code : DriftCode rom) (feet : ClearFeet rom)
    (transfer : FootDirection rom) (path : WindowRoom rom x n) : RecordedRoom rom x n := by
  obtain ⟨count,s,opening,room⟩ := path
  have initial := room.mapDrift (q := fun a b ↦ MotionPrefix x a b ∧ SecondSpan rom x s n a b)
    (fun _ _ h ↦ ⟨h.1,h.2.1⟩)
  refine ⟨count,s,opening,room.mapDrift ?_⟩
  rintro a b ⟨motion,_,check⟩
  refine ⟨motion,?_⟩
  intro short one start finish camera candidate budget
  have late := secondLower code feet initial opening short
  rcases check short one late start finish camera candidate budget with
    old | ⟨left,right,approach,tail,probes,pair,shallow⟩
  · exact old
  have base := (initial.mapDrift (q := MotionPrefix x) (fun _ _ h ↦ h.1)).projectMotion opening short
  have window := shallowRelease code feet base opening candidate motion camera budget
    short late left right approach tail probes pair
  obtain ⟨small,second,final⟩ := shallow window
  have len := window.2.1
  have pipe := base.pipe
  have cost := small.bound code feet transfer base.start opening candidate motion left right
    approach (by omega)
  have remaining := finalWindow code feet base opening candidate motion camera budget short left
    right approach tail window cost (second cost)
  have range := firstWallRange code feet base opening candidate motion budget short left right
    approach (by unfold ReleaseCheck; split; exact second cost; exact tail.lateRecovery)
  exact False.elim ((final remaining).excluded code range base.start opening candidate)

theorem RecordedRoom.windows (code : DriftCode rom) (path : RecordedRoom rom x n) :
    WindowRoom rom x n := by
  have time := path.lower code
  obtain ⟨count,s,op,room⟩ := path
  exact ⟨count,s,op,room.mapDrift fun _ _ h ↦
    ⟨h.1,⟨fun short ↦ by omega,fun short ↦ by omega⟩,fun short ↦ by omega⟩⟩

abbrev WindowRun (rom : Selector.ROM) := RunWithRoom (WindowRoom rom)

theorem RunWithRoom.optimal {pred : (Nat → Int) → Nat → Prop}
    (ok : Sound step) (one : step 1 4 2816) (four : step 4 8 768)
    (code : DriftCode rom) (lift : ∀ x n, RecordedRoom rom x n → pred x n)
    (project : ∀ x n, pred x n → RecordedRoom rom x n) :
    RunWithRoom pred step target [2816,768] 17865 ∧
    ∀ ws es axe, RunWithRoom pred step ws es axe → 17865 ≤ axe ∧
      (axe = 17865 → ws = target ∧ (∃ p q, es = [p,q] ∧ 2816 ≤ p ∧ 768 ≤ q) ∧
        ∃ (d : Direct axe), ∃ x main roof,
          pred x main ∧ CastlePath.Journey .start d.last (CastlePath.itinerary .start) ∧
          ExactSplits d ∧ 577 ≤ main ∧ 475 ≤ roof ∧ main+roof ≤ d.runFour ∧ d.runFour ≤ 1072) := by
  obtain ⟨reference,optimal⟩ := recordedOptimal ok one four code
  refine ⟨reference.map lift,?_⟩
  intro ws es axe run
  obtain ⟨lower,tie⟩ := optimal ws es axe (run.map project)
  refine ⟨lower,fun equal ↦ ?_⟩
  obtain ⟨route,edges,d,x,main,roof,record,rest⟩ := tie equal
  exact ⟨route,edges,d,x,main,roof,lift _ _ record,rest⟩

theorem windowOptimal (ok : Sound step) (one : step 1 4 2816) (four : step 4 8 768)
    (code : DriftCode rom) (feet : ClearFeet rom) (transfer : FootDirection rom) :
    WindowRun rom step target [2816,768] 17865 ∧
    ∀ ws es axe, WindowRun rom step ws es axe → 17865 ≤ axe ∧
      (axe = 17865 → ws = target ∧ (∃ p q, es = [p,q] ∧ 2816 ≤ p ∧ 768 ≤ q) ∧
        ∃ (d : Direct axe), ∃ x main roof,
          WindowRoom rom x main ∧ CastlePath.Journey .start d.last (CastlePath.itinerary .start) ∧
          ExactSplits d ∧ 577 ≤ main ∧ 475 ≤ roof ∧ main+roof ≤ d.runFour ∧ d.runFour ≤ 1072) :=
  RunWithRoom.optimal ok one four code (fun _ _ r ↦ r.windows code)
    (fun _ _ r ↦ r.recorded code feet transfer)

#print axioms windowOptimal
end Speedrun.Warps.WorldStore
