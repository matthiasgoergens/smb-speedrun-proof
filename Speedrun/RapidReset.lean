import Speedrun.PipeReset
import Speedrun.RapidWindow
import Speedrun.StaleRelease

namespace Speedrun.Warps.Skid
open Selector Offsets NES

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
    exact evidence.blocked code loop column gate gravity candidate opening left right (by omega) (by omega)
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

/-- Link the saved magnitude across two slow calls. The first
also reports its output speed, the second may end in a collision. -/
def ResetSelection (rom : ROM) (v : Nat → Int) :=
  Selector.Selector rom ∧
  ∃ (s : CPU) (reg : Byte) (buttons : Fin 4) (air next : Bool) (one two raw : Byte),
    (velocity s.ram).units ≤ 255 ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧ (s.ram 0x456).toNat < 128 ∧
    motion rom air s reg (fun m _ ↦ decide ((velocity m).units = v 1)) = true ∧
    motion rom air s reg (fun m _ ↦ decide (m 0x700 = one ∧ magnitude (m 0x57) < 25)) = true ∧
    SlowMove rom one two next raw ∧ AirSelection rom two (v 3)

theorem ResetSelection.incompatible (code : MotionCode rom) (path : ResetSelection rom v)
    (first : 512 ≤ v 1) (third : 704 ≤ v 3) : False := by
  obtain ⟨select,s,reg,buttons,air,next,one,two,raw,start,mask,cap,observed,seen,step,last⟩ := path
  have high := last.high code select (by omega)
  obtain ⟨_,_,eq⟩ := step.coast code high
  have initial : SlowMove rom (s.ram 0x700) one air (s.ram 12) :=
    ⟨s,reg,buttons,rfl,rfl,mask,cap,seen⟩
  obtain ⟨flying,neutral,_⟩ := initial.coast code (eq.symm ▸ high)
  rw [motion_result code air s reg buttons mask cap (fun _ w ↦ decide (w.units = v 1)),
      decide_eq_true_eq] at observed
  simp only [nextSpeed,flying,neutral,and_self,↓reduceIte] at observed
  omega

/-- On a grounded third move allow both direction bits if the
skid has cleared the input velocity. The speed and facing are
taken immediately after horizontal motion. -/
def ResetGround (rom : ROM) (v : Nat → Int) (f : Nat → Nat) :=
  ∃ (s : CPU) (reg : Byte) (buttons : Fin 4),
    0 ≤ (velocity s.ram).units ∧ (velocity s.ram).units ≤ 255 ∧
    (s.ram 12 = 3 → (velocity s.ram).units = 0) ∧ (s.ram 12).toNat < 4 ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    (∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t) ∧
    motion rom false s reg (fun m _ ↦ decide
      ((velocity m).units = v 3 ∧ (m 0x33).toNat = f 3)) = true

theorem ResetGround.incompatible (code : MotionCode rom) (path : ResetGround rom v f)
    (fast : 704 ≤ v 3) (away : f 3 ≠ 1) : False := by
  obtain ⟨s,reg,buttons,lo,hi,skid,raw,mask,⟨p,h,t,land,table⟩,observed⟩ := path
  have cap : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [table]
    cases p <;> cases h <;> cases t <;> decide
  rw [motion_facing code false s reg buttons mask cap
    (fun _ w d ↦ decide (w.units = v 3 ∧ d.toNat = f 3)),decide_eq_true_eq] at observed
  obtain ⟨speed,face⟩ := observed
  simp only [nextSpeed,Bool.false_eq_true,false_and,↓reduceIte,table] at speed
  have odd := (increasingFriction _ p h t buttons land lo (by omega)
    (by rw [speed]; omega))
  have dir : s.ram 12 = 1 ∨ s.ram 12 = 3 := by
    have bit : ∀ u : Byte, u.getLsbD 0 = decide (u.toNat % 2 = 1) := by decide
    have low := bit (s.ram 12 &&& s.ram 0x490)
    rw [BitVec.getLsbD_and,mask,odd.2,bit (s.ram 12)] at low
    simp only [decide_true,Bool.and_eq_true,decide_eq_true_eq] at low
    exact (by decide : ∀ d : Byte, d.toNat < 4 → d.toNat % 2 = 1 → d = 1 ∨ d = 3)
      _ raw low.1
  rcases dir with one | both
  · simp [facing,one,write] at face
    omega
  have small : (physics false p h false t).adder ≤ 456 := by
    cases p <;> cases h <;> cases t <;> decide
  have := skid both
  omega

theorem EdgeReset.speeds (edge : EdgeReset x a b) (trace : Recovery.Trace x b 21 v f)
    (slow : v 2 ≤ 255) :
    512 ≤ v 1 ∧ 248 ≤ v 2 ∧ 704 ≤ v 3 ∧ f 3 ≠ 1 ∧ f 4 ≠ 1 ∧ f 5 ≠ 1 := by
  have shifted : Recovery.Trace x (b+2) 19 (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) := by
    refine ⟨slow,fun i hi ↦ trace.step (2+i) (by omega),?_⟩
    intro i hi
    rw [Nat.add_assoc b 2 i]
    exact trace.move (2+i) (by omega)
  have init := trace.start
  have accel : v 1 ≤ max (v 0) 0 + 456 := (trace.step 0 (by decide)).gain
  have first : x (b+1) - x b ≤ max 0 (16*(v 1/256)) := trace.move 0 (by decide)
  have second : x (b+2) - x (b+1) ≤ max 0 (16*(v 2/256)) := trace.move 1 (by decide)
  unfold EdgeReset at edge
  refine ⟨by omega, nearPrefix shifted ?_⟩
  rw [show b+2+13 = b+15 by omega]
  omega

/-- The eleven- and twelve-move cases require different evidence.
No information is requested beyond the existing recovery horizon. -/
def RapidReset (rom : ROM) (x : Nat → Int) (a b n : Nat) :=
  463*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧ RapidEvidence rom x a b ∧
  (∃ v f, Recovery.Trace x b 21 v f ∧ (v 2 ≤ 255 ∨
    (466*256 ≤ x (a+1) ∧ FeetContact rom (x (b+2)) (v 2))) ∧
    (b = a+12 → GroundStart rom x b ∨ ResetSelection rom v ∨
      ResetGround rom v f ∨ ¬ EdgeReset x a b)) ∧
  (b = a+13 → PipeScroll.Entry x a b n ∨ (ClearFeet rom ∧ Approach rom x a))

theorem RapidReset.excluded (code : PairCode rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (gate : FootGate rom) (gravity : PlayerGravity rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576) (finish : b+21 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (budget : PipeBudget x a b n) (cover : RapidReset rom x a b n) : False := by
  obtain ⟨left,right,evidence,⟨v,f,trace,reset,eleven⟩,twelve⟩ := cover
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
  · rcases eleven edge.1 with grounded | path | ground | miss
    · have := grounded.advance code.movement
      unfold EdgeReset at edge
      omega
    · obtain ⟨fast,_,third,_⟩ := edge.speeds trace slow
      exact path.incompatible code.movement fast third
    · obtain ⟨_,_,third,away,_⟩ := edge.speeds trace slow
      exact ground.incompatible code.movement third away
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
  have cap := evidence.1.limit code.movement code.wall candidate opening
  have := (approach.loss code.movement code.wall feet cap (by omega)).2.1 near
  omega

#print axioms RapidReset.excluded
end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.rapidBoundary
