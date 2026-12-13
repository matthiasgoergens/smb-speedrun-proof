import Speedrun.PipeScroll
import Speedrun.DriftChain
import Speedrun.WallApproach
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
  573 + h ≤ n ∧ lost x b + 640*(576 - (n : Int)) + 256*h ≤ 14000 ∧
    k ≤ 14 ∧ slip x a b ≤ 975 ∧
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
  unfold Limits slip lost
  dsimp only
  refine ⟨by omega,by omega,by omega,?_,by omega,?_⟩
  · by_cases k : (b : Int)-a-1 ≤ 11 <;> omega
  · intro high
    omega

/-- Time the approach relative to the actual overshoot h. At the
earliest possible finish for that h, a first-wall hit below pixel
469 must occur on move 201. -/
def ApproachLimits (x : Nat → Int) (a b n : Nat) :=
  let h := x n/256 - 1348
  let k := (b : Int)-a-1
  (x (a+1) < 468*256 → 574+h ≤ n) ∧
  (x (a+1) < 467*256+64 → 575+h ≤ n) ∧
  (x (a+1) < 466*256+48 → 576+h ≤ n) ∧
  (n = 573+h → x (a+1) < 469*256 →
    a = 200 ∧ 468*256 ≤ x (a+1) ∧
      ((k = 8+h ∧ slip x a b ≤ 207) ∨
       (k = 9+h ∧ 120016 ≤ x (a+1) ∧ slip x a b ≤ 47)))

theorem approachLimits (code : MotionCode rom) (wall : ImpedeBlock rom)
    (feet : ClearFeet rom) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (bound : Limits x a b n)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (approach : Approach rom x a)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256) : ApproachLimits x a b n := by
  obtain ⟨hit,drift,time,_,_,_,_,_,v,f,r,_⟩ := candidate.1
  have gain := (pairedRecovery r).1
  have pre := candidate.2.2.1 s opening
  obtain ⟨one,two,three⟩ := approach.loss code wall feet cap (by omega)
  have cost := bound.2.1
  unfold lost at pre cost
  unfold slip at one two three
  have first : x (a+1) < 468*256 → 574 + (x n/256 - 1348) ≤ n := by
    intro hi
    have := one hi
    omega
  unfold ApproachLimits slip
  dsimp only
  refine ⟨first,fun hi ↦ ?_,fun hi ↦ ?_,?_⟩
  · have := two hi
    omega
  · have := three hi
    omega
  intro early near
  have atWall : 468*256 ≤ x (a+1) := by omega
  have clock : a = 200 := by omega
  refine ⟨clock,atWall,?_⟩
  by_cases k : (b : Int)-a-1 = 8+(x n/256-1348)
  · left
    omega
  right
  omega

/-- These clocks concern the same main room and the same projected
route. Nothing is assumed about the last three recovery moves that
would have been needed to use the longer tail bound. -/
def ContenderLimits (rom : ROM) (x : Nat → Int) (a b n ticks : Nat) :=
  ∀ scroll parser q, Code scroll → Motion scroll → PipeWindow.Crosses parser →
    Trace scroll parser x a b n q → RecoveryWindow rom x b →
    1048 ≤ ticks ∧ Limits x a b n ∧
      (ImpedeBlock rom → ClearFeet rom → Approach rom x a →
        DriftEvidence rom x a b → ApproachLimits x a b n)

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
  exact ⟨by omega,bound,fun wall feet approach evidence ↦
    approachLimits code wall feet candidate opening bound camera approach
      (evidence.limit code wall candidate opening)⟩

end Speedrun.Warps.Skid.PipeScroll
#print axioms Speedrun.Warps.Skid.PipeScroll.contenderLimits
