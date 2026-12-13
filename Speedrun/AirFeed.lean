import Speedrun.RapidGate

namespace Speedrun.Warps.Skid.Air
open Selector NES

abbrev Test := Int → Int → Byte → Bool

def observe (test : Test) (m : RAM) := test (packedY m) (verticalSpeed m) (m 0x709)

def resume (rom : ROM) (s : CPU) (test : Test) :=
  run rom (.before 0xbf59) (observe test) 14 0xb3b6 s

def finish (m : RAM) (test : Test) (force : Byte) :=
  let ok := test (packedY m) (verticalSpeed m) force
  choose (inv (equal (m 0x747) 0)) ok (choose (inv (equal (m 0x70e) 0)) false ok)

def Code (rom : ROM) :=
  (∀ (s : CPU) (post : RAM → Bool),
    run rom (.before 0xb3ac) post 20 0xb376 (s.store 0x704 0) =
      let m := (s.store 0x704 0).ram
      let keep := post m
      let fall := post (write m 0x709 (m 0x70a))
      let held := mask (mask (m 10) 128) (m 13)
      let rise := (arithmetic (m 0x708) (m 0xce) false true).1
      choose (inv (m 0x9f).msb) fall (choose (inv (equal held 0)) keep
        (choose (inv (ge rise (m 0x706))) keep fall))) ∧
  (∀ (s : CPU) (post : RAM → Bool),
    run rom (.before 0xb3ac) post 20 0xb36d (s.store 0x704 0) =
      post (write (s.store 0x704 0).ram 0x709 (s.ram 0x70a))) ∧
  ∀ s test, resume rom s test =
    choose (inv (equal (s.ram 14) 11)) (finish s.ram test (s.ram 0x709))
      (finish s.ram test 40)

def after (m : RAM) (test : Test) :=
  choose (inv (equal (m 14) 11)) (finish m test (m 0x709)) (finish m test 40)

private theorem same (b a : Bool) : choose b a a = a := by simp [choose]

private theorem horizontal (code : MotionCode rom) (s : CPU) (x : Byte) (test : Test) :
    motion rom true s x (fun m _ ↦ after m test) = after s.ram test := by
  have travel (m : RAM) :
      moveCheck rom {s with ram := m} x (fun n _ ↦ after n test) = after m test := by
    rw [move_model code.entry code.move]
    unfold finalRAM
    split <;> rfl
  have adjust (m : RAM) (b : Bool) :
      adjustTree m b (fun n ↦ after n test) = after m test := by
    cases b <;> simp only [adjustTree,saveMagnitude,↓reduceIte, Bool.false_eq_true]
    all_goals simp only [choose] <;> repeat' first | rfl | split
  rw [motion_calls code.calls]
  simp only [facing, true_or, ↓reduceIte,travel]
  split
  · rfl
  rw [code.friction]
  simp only [adjust,same]
  unfold choose
  repeat' first | rfl | split

/-- Project the dry selector, horizontal movement and spring check
onto the inputs of the vertical integrator. -/
def feed (rom : ROM) (drop : Bool) (s : CPU) (x : Byte) (test : Test) :=
  run rom (.before 0xb3ac) (fun m ↦
    motion rom true {s with ram := m} x (fun n a ↦ resume rom {s with ram := n, a := a} test))
    20 (if drop then 0xb36d else 0xb376) (s.store 0x704 0)

theorem descending (code : Code rom) (move : MotionCode rom) (drop : Bool) (s : CPU) (x : Byte)
    (test : Test) (down : 0 ≤ verticalSpeed s.ram) (mode : s.ram 14 ≠ 11) :
    feed rom drop s x test = finish s.ram test (s.ram 0x70a) := by
  have sign (u : Byte) : 0 ≤ signedByte u.toFin → u.msb = false := by
    revert u
    decide +kernel
  unfold verticalSpeed at down
  have clear := sign (s.ram 0x9f) (by omega)
  unfold feed
  have tail (t : CPU) : resume rom t test = after t.ram test := code.2.2 t test
  cases drop <;> simp only [Bool.false_eq_true,↓reduceIte,code.1,code.2.1,tail,horizontal move]
  all_goals
    simp [CPU.store,write,choose,inv,clear,after,equal,finish,packedY,verticalSpeed]
    exact fun h ↦ absurd h mode

#print axioms descending

/-- Only the four vertical bytes and selected rate pass into gravity.
No input mask, speed limit or horizontal velocity hypothesis. -/
def Step (rom : ROM) (y v z w : Int) (g : Nat) :=
  ∃ (s t : CPU) (x : Byte) (drop : Bool), packedY s.ram = y ∧ verticalSpeed s.ram = v ∧
    (s.ram 0x70a).toNat = g ∧ s.ram 14 ≠ 11 ∧
    feed rom drop s x (fun p q f ↦ decide (packedY t.ram = p ∧ verticalSpeed t.ram = q ∧
      t.ram 0x709 = f)) = true ∧
    gravityCall rom t (fun p f u r ↦ decide (256*p.toNat + (f.toNat : Int) = z ∧
      256*signedByte u.toFin + (r.toNat : Int) = w)) = true

theorem Step.integrate (code : Code rom) (move : MotionCode rom)
    (step : Step rom y v z w g) (down : 0 ≤ v) : Integrate rom y v z w g := by
  obtain ⟨s,t,x,drop,rfl,rfl,rfl,mode,run,call⟩ := step
  rw [descending code move drop s x _ down mode] at run
  simp only [finish,choose] at run
  have result : packedY t.ram = packedY s.ram ∧ verticalSpeed t.ram = verticalSpeed s.ram ∧
      t.ram 0x709 = s.ram 0x70a := by
    repeat' split at run
    all_goals first | contradiction | exact of_decide_eq_true run
  exact ⟨t,result.1,result.2.1,congrArg BitVec.toNat result.2.2,call⟩

#print axioms Step.integrate
/-- Before the apex we only need existence of an integration.
Afterwards the rate is the saved fall byte. -/
theorem Step.gravity (code : Code rom) (move : MotionCode rom)
    (step : Step rom y v z w g) :
    ∃ f, Integrate rom y v z w f ∧ (0 ≤ v → f = g) := by
  by_cases down : 0 ≤ v
  · exact ⟨g,step.integrate code move down,fun _ ↦ rfl⟩
  obtain ⟨s,t,x,drop,rfl,rfl,rfl,_,run,call⟩ := step
  have kept (test : Test) (seen : feed rom drop s x test = true) :
      ∃ f, test (packedY s.ram) (verticalSpeed s.ram) f = true := by
    unfold feed at seen
    have tail (u : CPU) : resume rom u test = after u.ram test := code.2.2 u test
    have ok (m : RAM) (h : after m test = true) :
        ∃ f, test (packedY m) (verticalSpeed m) f = true := by
      simp only [after,finish,choose] at h
      repeat' split at h
      all_goals first | contradiction | exact ⟨_,h⟩
    cases drop <;> simp only [Bool.false_eq_true,↓reduceIte,code.1,code.2.1,tail,horizontal move,choose] at seen
    all_goals repeat' split at seen
    all_goals
      have result := ok _ seen
      exact result
  obtain ⟨_,matched⟩ := kept _ run
  obtain ⟨pos,speed,_⟩ := of_decide_eq_true matched
  exact ⟨_,⟨t,pos,speed,rfl,call⟩,fun h ↦ absurd h down⟩

#print axioms Step.gravity
end Speedrun.Warps.Skid.Air
