import Speedrun.PipeScroll
import Speedrun.RecoveryTail

namespace Speedrun.Warps.Skid.PipeScroll
open Offsets Selector

/-- Recovery ends at the existing 21-update horizon. Only the five
calls straddling the walking cap require detailed motion evidence. -/
def RecoveryWindow (rom : ROM) (x : Nat → Int) (b : Nat) :=
  ∃ v f air, Recovery.Trace x b 21 v f ∧ TailCalls rom x b v f air

def Limits (x : Nat → Int) (a b n : Nat) :=
  let h := x n/256 - 1348
  let k := (b : Int)-a-1
  573 + h ≤ n ∧ k ≤ 14 ∧ slip x a b ≤ 975 ∧
    384*k + slip x a b + 640*(576 - (n : Int)) + 256*h ≤ 5568 ∧
    (896 ≤ slip x a b → n = 576 ∧ h = 0 ∧ (k = 11 ∨ k = 12))

theorem limits (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (finish : b+21 ≤ n-6) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (budget : PipeBudget x a b n)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (still : x n/256 ≤ x (n-1)/256) (window : RecoveryWindow rom x b) :
    Limits x a b n := by
  obtain ⟨v,f,air,trace,calls⟩ := window
  have price := tailPrice21 code trace calls
  have gain := (pairedRecovery trace).1
  have hit := candidate.1.1
  have drift := candidate.1.2.1
  have first := candidate.2.2.1 s opening
  have five : Window x (n-6) 5 stop := fun i h ↦ room.brake i (by omega)
  have brake := charge five
  have := room.room
  rw [show deficit stop 5 = 1536 by decide, show n-6+5 = n-1 by omega] at brake
  have tail := mono room.cap finish (by omega)
  have pipe := room.pipe
  have duration := budget.2.2.1
  unfold lost at first price tail brake
  unfold Limits slip
  dsimp only
  refine ⟨by omega,by omega,?_,by omega,?_⟩
  · by_cases k : (b : Int)-a-1 ≤ 11 <;> omega
  · intro high
    omega

/-- These clocks concern the same main room and the same projected
route. Nothing is assumed about the last three recovery moves that
would have been needed to use the longer tail bound. -/
def ContenderLimits (rom : ROM) (x : Nat → Int) (a b n ticks : Nat) :=
  ∀ scroll parser q, Code scroll → Motion scroll → PipeWindow.Crosses parser →
    Trace scroll parser x a b n q → RecoveryWindow rom x b →
    1048 ≤ ticks ∧ Limits x a b n

theorem contenderLimits (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (time : n+475 ≤ ticks) (fast : ticks ≤ 1051) (finish : b+21 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (budget : PipeBudget x a b n)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256) :
    ContenderLimits rom x a b n ticks := by
  intro scroll parser q run move gate path window
  have still := stationary run move gate room (by omega) candidate budget path
  have bound := limits code room (by omega) finish candidate opening budget camera still window
  have := room.pipe
  have := bound.1
  exact ⟨by omega,bound⟩

end Speedrun.Warps.Skid.PipeScroll
#print axioms Speedrun.Warps.Skid.PipeScroll.contenderLimits
