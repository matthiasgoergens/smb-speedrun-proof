import Speedrun.EarlyLanding
import Speedrun.GateSpan

namespace Speedrun.Warps.WorldStore
open Skid FreezeSearch

/-- Check just one qualifying span in a loose drift. If a landing
interrupts the descent, check the later advance in isolation. -/
def SecondSpan (rom : Selector.ROM) (x : Nat → Int) (s : Nat → World11.Accel.Frame)
    (n a b : Nat) :=
  FirstEight rom x n a b ∧
  (n ≤ 576 → (n:Int) = 574 + (x n/256 - 1348) →
    BumpEvidence rom x s n a b ∨
    (466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧ PipeScroll.Entry x a b n ∧
      PipeScroll.RecoveryWindow rom x b ∧
      (slip x a b ≤ 223 → ProbeSeries rom x a (a+1)) ∧
      (x (a+1) < 468*256 → Approach rom x a) ∧
      ((∃ i j, RestartGate x a b i j) → slip x a b ≤ 463 →
        Spanned rom x a b ∨ Restarted rom x a b ∨ LandingBreak rom x a b ∨
          EarlyLanding rom x a b)))

theorem secondLower (code : DriftCode rom) (feet : ClearFeet rom)
    (room : RoomWith x (fun a b ↦ MotionPrefix x a b ∧ SecondSpan rom x s n a b) n count)
    (opening : Drop.Opening x s) (short : n ≤ 576) :
    575 + (x n/256 - 1348) ≤ (n:Int) := by
  have first := firstEightLower code
    (room.mapDrift (q := fun a b ↦ MotionPrefix x a b ∧ FirstEight rom x n a b)
      (fun _ _ h ↦ ⟨h.1,h.2.1⟩)) opening short
  apply Int.le_of_not_gt
  intro early
  have clock : (n:Int) = 574 + (x n/256 - 1348) := by omega
  obtain ⟨_,r,a,b,_,finish,camera,candidate,fail,motion,_,check⟩ := room.recorded opening short
  rcases check short clock with old | ⟨left,right,entry,recovery,probes,approach,cover⟩
  · exact old.excluded code r short opening finish camera candidate
      (pipeBudget r short finish candidate opening camera) fail motion
  have pair := gateRestart code r opening candidate motion left right finish camera entry recovery
    probes short clock feet approach
  have window := (nextEightWindow code r opening candidate motion (by omega) (by omega)
    finish camera entry recovery probes short clock).2.2
  rcases cover pair (by omega) with flight | restart | landing | side
  · exact flight.excluded code r.start opening candidate
  · exact restart.excluded code
  · exact landing.excluded code
  exact (side.project code left right (by omega) (by have := r.pipe; omega)).excluded code

theorem secondFour (code : DriftCode rom) (feet : ClearFeet rom)
    (room : RoomWith x (fun a b ↦ MotionPrefix x a b ∧ SecondSpan rom x s n a b) n count)
    (opening : Drop.Opening x s) (roof : Roof.Path y v t m)
    (total : n+m ≤ ticks) (early : ticks ≤ 1051) :
    1050 + (x n/256-1348) ≤ (ticks:Int) ∧ x n/256 ≤ 1349 := by
  have := Roof.lower roof
  have := secondLower code feet room opening (by omega)
  omega

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.secondLower
#print axioms Speedrun.Warps.WorldStore.secondFour
