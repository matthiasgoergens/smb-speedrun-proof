import Speedrun.WallApproach
import Speedrun.PipeScroll

namespace Speedrun.Warps.OpenFourExample
open Offsets World11.Accel

/-- A prescribed release followed by fourteen air calls with Right and
then grounded Right+B. No link to the preceding collision is assumed. -/
def controls (i : Nat) : Input :=
  if i < 14 then ⟨1,false,true⟩ else ⟨65,true,false⟩

def recoverAt : Nat → Frame
  | 0 => ⟨121584,⟨0,100⟩,3,2,1,0,true⟩
  | i+1 => (recoverAt i).next (controls i)

/-- Change to the walking limit with both directions, then hold Left
for four updates and press Down on the last. -/
def brake : Nat → Frame
  | 0 => recoverAt 360
  | i+1 => (brake i).next ⟨if i = 0 then 3 else if i = 5 then 4 else 2,true,false⟩

set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

theorem finish : (brake 6).x = 345312 ∧ (brake 6).velocity.units = 4064 := by
  decide +kernel

def approach : Nat → Frame
  | 0 => Drop.play 50
  | i+1 => (approach i).next ⟨65,true,false⟩

/-- Supply the impact and eight pushes by displacement only.
The two sides use independent horizontal frame histories. -/
def pos (i : Nat) : Int :=
  if i ≤ 50 then (Drop.play i).x
  else if i ≤ 199 then (approach (i-50)).x
  else if i < 208 then 119536 + 256*((i : Int)-200)
  else if i ≤ 568 then (recoverAt (i-208)).x
  else (brake (i-568)).x

theorem opening : Drop.Opening pos Drop.play := by
  have o := Drop.witness
  exact { o with pos := fun i hi ↦ by simp [pos,hi] }

theorem cap : ∀ i < 574, pos (i+1) ≤ pos i + 640 := by
  have h : ∀ i : Fin 574, pos (i.val+1) ≤ pos i.val + 640 := by decide +kernel
  exact fun i hi ↦ h ⟨i,hi⟩

def speed (i : Nat) := (recoverAt i).velocity.units
def face (i : Nat) := (recoverAt i).face

theorem trace : Recovery.Trace pos 208 360 speed face := by
  have ready (i : Nat) : (recoverAt i).Ready := by
    induction i with
    | zero => simp [Frame.Ready,recoverAt,NES.Velocity.bounded,NES.speedLimit,
        NES.Velocity.units,NES.signedByte] <;> decide
    | succ i ih => exact (recoverAt i).ready_next _ ih
  refine ⟨by decide,fun i _ ↦ Recovery.ofFrame _ (controls i) (ready i),?_⟩
  have moves : ∀ i : Fin 360, pos (208+i.val+1) - pos (208+i.val) ≤
      max 0 (16*(speed (i.val+1)/256)) := by decide +kernel
  exact fun i hi ↦ moves ⟨i,hi⟩

theorem room : FreezeSearch.Room pos 574 1 := by
  refine ⟨by decide,opening.window,cap,by decide,⟨132,?_,by decide +kernel⟩,?_,by decide +kernel⟩
  · exact .run (.bump (.run .start (b := 199) (w := 112) (by decide) (by decide))
      (b := 208) (w := 132) (by decide +kernel)
      (by unfold FreezeSearch.Average; decide +kernel) (by decide)
      (by decide +kernel) (v := speed) (f := face)
      ⟨trace.start,fun i h ↦ trace.step i (by omega),fun i h ↦ trace.move i (by omega)⟩) (by decide) (by decide)
  · have h : ∀ i : Fin 6, pos (574-6+i.val+1) - pos (574-6+i.val) ≤
        min 640 (16*(stop i.val/256)) := by decide +kernel
    exact fun i hi ↦ h ⟨i,hi⟩

theorem search : FourTwo.Search 1049 1 pos :=
  ⟨574,475,_,_,_,room,Roof.witness,by decide⟩

/-- The final brake starts 16 subpixels short of the pipe pixel.
Even if all eight synthetic pushes were possible, the first vertical
pipe call would scroll the camera beyond the last safe origin. -/
theorem failsPipe (code : Skid.PipeScroll.Code scroll) (move : Skid.PipeScroll.Motion scroll)
    (gate : PipeWindow.Crosses parser) :
    ¬ Skid.PipeScroll.Trace scroll parser pos 199 208 574 q := by
  intro path
  have previous : pos (574-1) = 345072 := by decide +kernel
  have cross : pos (574-1) / 256 < pos 574 / 256 := by
    have := room.pipe
    omega
  have lead : pos (208+15)/256 - pos (199+1)/256 = 21 := by decide +kernel
  have last := room.pipe
  have entry := path.entry
  obtain ⟨kept,_,dist⟩ := Skid.PipeScroll.steps code move gate room path cross 1 (by decide)
  have := PipeWindow.bound gate kept
  omega

#print axioms failsPipe

/-- Change the 4-2 movement and card, leaving the castle time open. -/
def ending (lastTicks : Nat) : Direct (15200 + lastTicks) where
  first := referenceSplits.first
  warpOne := referenceSplits.warpOne
  four := referenceSplits.four
  warpFour := 1870
  eight := referenceSplits.eight
  two := referenceSplits.two
  three := referenceSplits.three
  last := lastTicks
  runOne := referenceSplits.runOne
  runFour := 1049
  grabTwo := referenceSplits.grabTwo
  doorTwo := referenceSplits.doorTwo
  grabThree := referenceSplits.grabThree
  doorThree := referenceSplits.doorThree
  opening := referenceSplits.opening
  tunnel := referenceSplits.tunnel
  toFour := referenceSplits.toFour
  firstCastle := referenceSplits.firstCastle
  toEight := ⟨1866,by decide,by decide,by decide⟩
  secondCastle := referenceSplits.secondCastle
  bullet := referenceSplits.bullet
  hammer := referenceSplits.hammer
  elapsed := by
    change 15200 + lastTicks ≤ 15200 + lastTicks
    exact Nat.le_refl _

def direct : Direct 17844 := ending 2644

theorem tight : AnyPercent.OpenFour target 17844 ∧ ¬ AnyPercent.Model target 17844 := by
  refine ⟨.inr ⟨rfl,direct,1,pos,covered_reference,.inl Wall.reference,
    AnyPercent.castle_ref.route,search⟩,?_⟩
  intro model
  have := (AnyPercent.minimum model).1
  omega

/-- The projection asks for a full pixel immediately after impact.
Even the first update fails the ordinary approach test. -/
theorem failsFirst (movement : Selector.MotionCode rom) (wall : Selector.ImpedeBlock rom)
    (feet : Skid.ClearFeet rom) : ¬ Skid.Approach rom pos 199 := by
  intro h
  have gain : pos (199+1+1) - pos (199+1) = 256 := by decide +kernel
  have bound := h.first movement wall feet (by decide +kernel) (by omega)
  omega

end Speedrun.Warps.OpenFourExample
#print axioms Speedrun.Warps.OpenFourExample.failsFirst
#print axioms Speedrun.Warps.OpenFourExample.tight
