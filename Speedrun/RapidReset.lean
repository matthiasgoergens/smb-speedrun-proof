import Speedrun.PipeReset
import Speedrun.RapidWindow

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- No extra recovery moves or detailed selector calls. -/
theorem reset21 (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (trace : Recovery.Trace x b 21 v f) (slow : v 2 ≤ 255) :
    a+12 ≤ b ∧ b ≤ a+13 ∧ lost x b ≤ 13392 ∧
    lost x b + 8224 ≤ lost x (b+21) ∧ x (b+15) - x b ≤ 2544 ∧
    x (b+15) - x (b+2) ≤ 2512 ∧ x (b+2) ≤ x (b+1) := by
  have shifted : Recovery.Trace x (b+2) 19 (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) := by
    refine ⟨slow,fun i hi ↦ trace.step (2+i) (by omega),?_⟩
    intro i hi
    rw [Nat.add_assoc b 2 i]
    exact trace.move (2+i) (by omega)
  obtain ⟨gain,loss⟩ := pairedNineteen shifted
  rw [show b+2+13 = b+15 by omega] at gain
  rw [show b+2+19 = b+21 by omega] at loss
  have init := trace.start
  have accel : v 1 ≤ max (v 0) 0 + 456 := (trace.step 0 (by decide)).gain
  have first : x (b+1) - x b ≤ max 0 (16*(v 1/256)) := trace.move 0 (by decide)
  have second : x (b+2) - x (b+1) ≤ max 0 (16*(v 2/256)) := trace.move 1 (by decide)
  have pre := candidate.2.2.1 s opening
  have budget := candidate.2.1
  obtain ⟨impact,cap,_,_,_,_,camera,_⟩ := candidate.1
  unfold lost at pre budget loss ⊢
  omega

/-- A gap of at most fifteen subpixels at the camera check.
All remainders are in 1/256 pixel units. -/
def EdgeReset (x : Nat → Int) (a b : Nat) :=
  b = a+12 ∧ 224 ≤ slip x a b ∧ slip x a b ≤ 239 ∧
  240 ≤ x (a+1)%256 ∧ 16 ≤ x b%256 ∧ x b%256 ≤ 31 ∧
  17 ≤ x (b+2) - x b ∧ 17 ≤ x (b+1) - x b ∧
  2529 ≤ x (b+15) - x b ∧ x (b+15)%256 ≤ 15

theorem rapidBoundary (code : PairCode rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (gate : FootGate rom) (gravity : PlayerGravity rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (trace : Recovery.Trace x b 21 v f) (slow : v 2 ≤ 255)
    (left : 463*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (evidence : RapidEvidence rom x a b) :
    EdgeReset x a b ∨ (b = a+13 ∧ a ≤ 199 ∧ x (a+1) < 467*256+64 ∧
      224 ≤ slip x a b ∧ slip x a b ≤ 352 ∧ 21488 ≤ lost x (b+21)) := by
  obtain ⟨lo,hi,cost,loss,gain,rest,second⟩ := reset21 candidate opening trace slow
  have slack : 224 ≤ slip x a b := by
    apply Int.le_of_not_gt
    intro small
    exact evidence.blocked code loop column gate gravity left right (by omega) (by omega)
  have pre := candidate.2.2.1 s opening
  obtain ⟨impact,cap,_,_,_,_,camera,_⟩ := candidate.1
  unfold lost at pre cost loss ⊢
  unfold slip at slack
  by_cases eleven : b = a+12
  · left
    unfold EdgeReset slip
    omega
  right
  unfold slip
  omega

/-- The first recovery call alone suffices on the ground. -/
def GroundStart (rom : ROM) (x : Nat → Int) (b : Nat) :=
  ∃ u w face next, 0 ≤ u ∧ u ≤ 255 ∧ Call rom 0 (x b) (x (b+1)) u w face next false

theorem GroundStart.advance (code : MotionCode rom) (start : GroundStart rom x b) :
    x (b+1) - x b ≤ 16 := by
  obtain ⟨u,w,face,next,lo,hi,call⟩ := start
  obtain ⟨_,move,ground,_⟩ := call.bounds code
  have := ground (.inl rfl) rfl lo hi
  omega

/-- The eleven- and twelve-move cases require different evidence.
No information is requested beyond the existing recovery horizon. -/
def RapidReset (rom : ROM) (x : Nat → Int) (a b n : Nat) :=
  463*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧ RapidEvidence rom x a b ∧
  (∃ v f, Recovery.Trace x b 21 v f ∧ (v 2 ≤ 255 ∨
    (466*256 ≤ x (a+1) ∧ FeetContact rom (x (b+2)) (v 2)))) ∧
  (b = a+12 → GroundStart rom x b ∨ ¬ EdgeReset x a b) ∧
  (b = a+13 → PipeScroll.Entry x a b n ∨ (ClearFeet rom ∧ Approach rom x a))

theorem RapidReset.excluded (code : PairCode rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (gate : FootGate rom) (gravity : PlayerGravity rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576) (finish : b+21 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (budget : PipeBudget x a b n) (cover : RapidReset rom x a b n) : False := by
  obtain ⟨left,right,evidence,⟨v,f,trace,reset⟩,eleven,twelve⟩ := cover
  have slow : v 2 ≤ 255 := by
    rcases reset with slow | ⟨near,hit⟩
    · exact slow
    obtain ⟨_,_,_,_,_,_,_⟩ := (schedule candidate opening).2.2 near right
    have move := charge (recovery_window trace (k := 2) (by decide) (by decide))
    rw [show deficit Recovery.limit 2 = 1184 by decide] at move
    unfold lost at move
    exact hit.slow code.direction code.foot code.probe code.scroll code.head code.bump
      code.wall (secondProgress candidate trace near) (by omega)
  rcases rapidBoundary code loop column gate gravity candidate opening trace slow
    left right evidence with edge | ⟨time,_,near,_,slack,loss⟩
  · rcases eleven edge.1 with grounded | miss
    · have := grounded.advance code.movement
      unfold EdgeReset at edge
      omega
    exact miss edge
  rcases twelve time with entry | ⟨feet,approach⟩
  · have still := entry.still room short candidate budget
    have five : Window x (n-6) 5 stop := fun i h ↦ room.brake i (by omega)
    have brake := charge five
    have := room.room
    rw [show deficit stop 5 = 1536 by decide, show n-6+5 = n-1 by omega] at brake
    have tail := mono room.cap finish (by omega)
    have pipe := room.pipe
    unfold lost at loss tail brake
    omega
  have := (approach.loss code.movement code.wall feet evidence.1 (by omega)).2.1 near
  omega

#print axioms RapidReset.excluded
end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.rapidBoundary
