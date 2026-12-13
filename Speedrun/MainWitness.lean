import Speedrun.DriftRoom
import Speedrun.FourTwo

namespace Speedrun.Warps.MainWitness
open World11.Accel Offsets Skid

/-- HappyLee's 4-2 release at QuickNES frame 6801. Keep both
direction bits through the first skid and during the second turn. -/
def pad (i : Nat) : Input :=
  ⟨if i = 0 then 3 else if i = 1 then 65 else if i < 11 then 1
   else if i < 22 then 3 else 65, true, false⟩

def recover : Nat → Frame
  | 0 => ⟨123232,⟨0,244⟩,1,2,38,0,false⟩
  | i+1 => (recover i).next (pad i)

/-- Position after i movement updates. The two retreats at 208
and 212 are both included in the same frozen camera interval. -/
def pos (i : Nat) : Int :=
  if i ≤ 50 then (Drop.play i).x
  else if i ≤ 200 then
    23824 + 640*((i:Int)-50) - 16*↑(min 8 (i-165)) - 32*↑(min 5 (i-180))
  else if i = 201 then 119920
  else if i < 219 then
    120160 + 256*((i:Int)-202) - (if 204 ≤ i then 256 else 0)
      - (if 208 ≤ i then 512 else 0) - (if 212 ≤ i then 512 else 0)
  else if i ≤ 259 then (recover (i-219)).x
  else if i ≤ 582 then
    136864 + 640*((i:Int)-259) - 16*↑(min 3 (i-398)) - 16*↑(min 4 (i-542))
      - (if i = 582 then 16 else 0)
  else match i with
    | 583 => 343840
    | 584 => 344192
    | 585 => 344512
    | 586 => 344816
    | 587 => 345088
    | _ => 345328

theorem opening : Drop.Opening pos Drop.play :=
  { Drop.witness with pos := fun i hi ↦ by simp [pos,hi] }

def driftSpeed (i : Nat) : Int := if i = 201 then 216 else 244

set_option maxRecDepth 8192
set_option maxHeartbeats 2500000

theorem drift : BurstSteps pos driftSpeed (fun _ ↦ 1) 201 219 := by
  have steps : ∀ i : Fin 18, pos (201+i.val+1) - pos (201+i.val) ≤ 256 := by decide +kernel
  intro i lo hi
  have move := steps ⟨i-201,by omega⟩
  simp only [show 201+(i-201) = i by omega] at move
  simp only [BurstStep,driftSpeed]
  refine ⟨244,⟨?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> (repeat' split) <;> omega

theorem recovery : Recovery.Trace pos 219 40
    (fun i ↦ (recover i).velocity.units) (fun i ↦ (recover i).face) := by
  have ready (i : Nat) : (recover i).Ready := by
    induction i with
    | zero => simp [Frame.Ready,recover,NES.Velocity.bounded,NES.speedLimit,
        NES.Velocity.units,NES.signedByte] <;> decide
    | succ i ih => exact (recover i).ready_next _ ih
  refine ⟨by decide,fun i _ ↦ Recovery.ofFrame _ (pad i) (ready i),?_⟩
  have moves : ∀ i : Fin 40, pos (219+i.val+1) - pos (219+i.val) ≤
      max 0 (16*((recover (i.val+1)).velocity.units/256)) := by decide +kernel
  exact fun i hi ↦ moves ⟨i,hi⟩

theorem room : FreezeSearch.RoomWith pos (FreezeSearch.MotionPrefix pos) 588 1 := by
  refine ⟨by decide,opening.window,?_,by decide,⟨132,?_,by decide⟩,?_,by decide⟩
  · have h : ∀ i : Fin 588, pos (i.val+1) ≤ pos i.val + 640 := by decide +kernel
    exact fun i hi ↦ h ⟨i,hi⟩
  · have segment : FreezeSearch.MotionPrefix pos 200 219 :=
      ⟨driftSpeed,fun _ ↦ 1,by decide,fun i lo hi ↦ drift i lo (by omega)⟩
    exact .run (.bump (.run .start (b := 200) (w := 112) (by decide) (by decide))
      (b := 219) (w := 132) (by decide +kernel) segment (by decide)
      (by decide +kernel) (v := fun i ↦ (recover i).velocity.units) (f := fun i ↦ (recover i).face)
      ⟨recovery.start,fun i h ↦ recovery.step i (by omega),fun i h ↦ recovery.move i (by omega)⟩)
      (by decide) (by decide)
  · have h : ∀ i : Fin 6, pos (582+i.val+1) - pos (582+i.val) ≤
        min 640 (16*(stop i.val/256)) := by decide +kernel
    exact fun i hi ↦ h ⟨i,hi⟩

#print axioms room
end Speedrun.Warps.MainWitness
