import Speedrun.ResetGap
import Speedrun.GroundLink
import Speedrun.RapidWindow
import Speedrun.EarlyTakeoff

namespace Speedrun.Warps.Skid
open Selector World11.Jump

/-- At a potential large reset, check a landing, a linked ground
update, or an ordinary jump begun since the interruption. The last
case allows waiting before takeoff but excludes a head reversal. -/
def RestartProbe (rom : ROM) (age : Nat) (y w : Int) :=
  (∃ h : Nat, ∃ base state, y/256 = (h:Int) ∧ Snapped rom h base state) ∨
  GroundSnap.Link rom y ∨
  ∃ k c, ∃ v : Nat → Int, 1 ≤ k ∧ k ≤ age ∧ v 0 = World11.Jump.launch c ∧
    (∀ j < k, v (j+1) ≤ v j + gravity c j) ∧ v k = w

def Restart (rom : ROM) (x v : Nat → Int) (i j : Nat) :=
  StripCode rom ∧ OffsetCode rom ∧
  ∃ d, i ≤ d ∧ d ≤ j ∧ ∀ t, d ≤ t → t ≤ j → t < d+6 → LargeReset x v t →
    x (t+1) < 479*256 ∧
    ∃ y w, RapidStep rom (x t) (x (t+1)) y w ∧ RestartProbe rom (t-d) y w

theorem Restart.excluded (code : PairCode rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (gate : FootGate rom)
    (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (far : 477*256 ≤ x b) (quiet : ¬ FastFour x v (a+1) b)
    (lo : a+1 ≤ i) (hi : j < b) (last : LargeReset x v j)
    (restart : Restart rom x v i j) : False := by
  obtain ⟨strip,offset,d,l,h,checks⟩ := restart
  obtain ⟨t,td,tj,age,reset⟩ := steps.resetSoon start candidate opening left right far
    quiet (by omega) hi h last
  obtain ⟨high,y,w,path,probe⟩ := checks t td tj age reset
  have time := (shortlist candidate opening).1
  have tail := steps.interval start time quiet (by omega : a+1 ≤ t+1)
    (by omega : t+1 ≤ b) (Nat.le_refl _)
  have gain := reset.2
  obtain ⟨_,down,band⟩ := path.foot code.movement code.wall loop column strip gate offset
    (by omega) (by omega) high
  rcases probe with ⟨height,base,state,eq,land⟩ | ground | ⟨k,c,u,_,le,init,step,rfl⟩
  · have := (land.result code.snap).1
    omega
  · have := ground.aligned code.snap code.wall
    omega
  have := risingEight c u init step (by omega)
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.Restart.excluded
