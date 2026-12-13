import Speedrun.WindowRun

namespace Speedrun.Warps.WorldStore
open AnyPercent Skid FreezeSearch

/-- One local rule at every competitive room clock. The second
recovery observation is conditional on position. The pair is
selected from the actual drift, with no choice of release time. -/
def FirstWall (rom : Selector.ROM) (x : Nat → Int) (n a b : Nat) :=
  466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
  (x (a+1) < 468*256 → Approach rom x a) ∧
  ReleaseCheck rom x a b n ∧
  LastCheck rom x a b

theorem FirstWall.excluded (code : DriftCode rom) (feet : ClearFeet rom)
    (room : Room x n count) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x a b) (motion : MotionPrefix x a b)
    (budget : PipeBudget x a b n) (short : n ≤ 576)
    (path : FirstWall rom x n a b) : False := by
  obtain ⟨left,right,approach,recovery,last⟩ := path
  have range := firstWallRange code feet room opening candidate motion budget short
    left right approach recovery
  exact last.excluded code range room.start opening candidate

/-- Retain the option of an existing recorded collision explanation,
including for impacts elsewhere in the room. -/
def FirstWallCheck (rom : Selector.ROM) (x : Nat → Int) (s : Nat → World11.Accel.Frame)
    (n count a b : Nat) :=
  n ≤ 576 → count = 1 → 50 ≤ a → b+21 ≤ n-6 →
    x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 →
    FourTwo.Contender x a b → PipeBudget x a b n →
    FirstWall rom x n a b ∨ BumpEvidence rom x s n a b

def FirstWallRoom (rom : Selector.ROM) (x : Nat → Int) (n : Nat) :=
  ∃ count s, Drop.Opening x s ∧ RoomWith x
    (fun a b ↦ MotionPrefix x a b ∧ FirstWallCheck rom x s n count a b) n count

theorem RecordedRoom.firstWall (path : RecordedRoom rom x n) : FirstWallRoom rom x n := by
  obtain ⟨count,s,op,room⟩ := path
  refine ⟨count,s,op,room.mapDrift ?_⟩
  rintro a b ⟨motion,check⟩
  exact ⟨motion,fun short one start finish camera candidate budget ↦
    .inr (check short one start finish camera candidate budget)⟩

theorem FirstWallRoom.recorded (code : DriftCode rom) (feet : ClearFeet rom)
    (path : FirstWallRoom rom x n) : RecordedRoom rom x n := by
  obtain ⟨count,s,opening,room⟩ := path
  have horizontal := room.mapDrift (q := MotionPrefix x) (fun _ _ h ↦ h.1)
  refine ⟨count,s,opening,room.mapDrift ?_⟩
  rintro a b ⟨motion,check⟩
  refine ⟨motion,?_⟩
  intro short one start finish camera candidate budget
  rcases check short one start finish camera candidate budget with wall | old
  · exact False.elim (wall.excluded code feet (horizontal.projectMotion opening short)
      opening candidate motion budget short)
  exact old

abbrev FirstWallRun (rom : Selector.ROM) := RunWithRoom (FirstWallRoom rom)

theorem firstWallOptimal (ok : Sound step) (one : step 1 4 2816) (four : step 4 8 768)
    (code : DriftCode rom) (feet : ClearFeet rom) :
    FirstWallRun rom step target [2816,768] 17865 ∧
    ∀ ws es axe, FirstWallRun rom step ws es axe → 17865 ≤ axe ∧
      (axe = 17865 → ws = target ∧ (∃ p q, es = [p,q] ∧ 2816 ≤ p ∧ 768 ≤ q) ∧
        ∃ (d : Direct axe), ∃ x main roof,
          FirstWallRoom rom x main ∧ CastlePath.Journey .start d.last (CastlePath.itinerary .start) ∧
          ExactSplits d ∧ 577 ≤ main ∧ 475 ≤ roof ∧ main+roof ≤ d.runFour ∧ d.runFour ≤ 1072) :=
  RunWithRoom.optimal ok one four code (fun _ _ r ↦ r.firstWall)
    (fun _ _ r ↦ r.recorded code feet)

#print axioms FirstWall.excluded
#print axioms firstWallOptimal
end Speedrun.Warps.WorldStore
