import Speedrun.JumpGate
import Speedrun.OpeningJump

namespace Speedrun.Selector

open World11.Jump

abbrev LaunchTest := Byte → Byte → Byte → Byte → Byte → Bool

def vertical (test : LaunchTest) (m : RAM) :=
  test (m 0x416) (m 0x9f) (m 0x433) (m 0x709) (m 0x70a)

def launchClass (speed : Byte) : Class :=
  if speed < 16 then .slow else if speed < 25 then .medium else .fast

def initBytes (test : LaunchTest) (c : Class) :=
  test 0 (BitVec.ofInt 8 (World11.Jump.launch c / 256)) 0
    (BitVec.ofInt 8 (gravity c 0)) (BitVec.ofInt 8 (gravity c 1))

def onLand (m : RAM) : RAM :=
  fun j => if j = 0x704 then 0 else m j

/-- Read the selector inputs and vertical setup at the same boundary. -/
abbrev JointTest := Byte → Byte → Byte → Byte → Byte → Byte → Byte → Byte → Byte → Byte → LaunchTest

def selectorFields (test : JointTest) (m : RAM) :=
  test (m 0x1d) (m 0x700) (m 0x74e) (m 0xc) (m 0x45) (m 0xa)
    (m 0x783) (m 0x703) (m 0xe) (m 0x33)

def joint (test : JointTest) (m : RAM) := vertical (selectorFields test m) m

def JumpTree (rom : ROM) : Prop :=
  ∀ (m : RAM) (a y : Byte) (z c n : Bool) (test : JointTest),
    run rom (.before 0xb51c) (joint test) 80 0xb450 ⟨onLand m,a,y,z,c,n⟩ =
    let idle := joint test m
    let start := selectorFields test (write m 0x1d 1)
    let row := fun cls => choose (equal (m 0x754) 0) (initBytes start cls) (initBytes start cls)
    let rows := choose (inv (ge (m 0x700) 9)) (row .slow)
      (choose (inv (ge (m 0x700) 16)) (row .slow)
        (choose (inv (ge (m 0x700) 25)) (row .medium)
          (choose (inv (ge (m 0x700) 28)) (row .fast) (row .fast))))
    let button := mask (m 10) 128
    let climb := mask (m 11) (m 0x490)
    choose (inv (equal (m 0x1d) 3))
      (choose (inv (equal (m 0x70e) 0)) idle
        (choose (equal button 0) idle
          (choose (equal (mask button (m 13)) 0)
            (choose (equal (m 0x1d) 0) rows idle) idle)))
      (choose (equal climb 0) false (choose (inv (equal (mask climb 8) 0)) false false))

theorem jump_model {rom : ROM} (verified : JumpTree rom)
    (s : CPU) (land : s.ram 0x704 = 0) (free : s.ram 0x1d ≠ 3) (test : JointTest) :
    run rom (.before 0xb51c) (joint test) 80 0xb450 s =
      if Speedrun.Selector.launch s.ram then
        initBytes (selectorFields test (write s.ram 0x1d 1)) (launchClass (s.ram 0x700))
      else joint test s.ram := by
  have eq : onLand s.ram = s.ram := by
    funext j
    unfold onLand
    split <;> grind
  have h := verified s.ram s.a s.y s.zero s.carry s.negative test
  rw [eq] at h
  rw [h]
  simp [choose,inv,equal,mask,ge,launchClass,Speedrun.Selector.launch]
  grind

theorem gate_of_tree {rom : ROM} (verified : JumpTree rom) : JumpGate rom := by
  intro m a y z c n test land free
  let select : JointTest := fun state speed area lr moving ab timer running engine face _ _ _ _ _ =>
    test state speed area lr moving ab timer running engine face
  exact jump_model verified ⟨m,a,y,z,c,n⟩ land free select

theorem launch_model {rom : ROM} (verified : JumpTree rom)
    (s : CPU) (land : s.ram 0x704 = 0) (free : s.ram 0x1d ≠ 3)
    (takeoff : Speedrun.Selector.launch s.ram = true) (test : LaunchTest) :
    run rom (.before 0xb51c) (vertical test) 80 0xb450 s =
      initBytes test (launchClass (s.ram 0x700)) := by
  have h := jump_model verified s land free (fun _ _ _ _ _ _ _ _ _ _ => test)
  rw [takeoff,ite_eq_left rfl] at h
  exact h

end Speedrun.Selector

#print axioms Speedrun.Selector.launch_model
