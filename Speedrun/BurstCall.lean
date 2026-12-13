import Speedrun.BrakeFloor

namespace Speedrun.Warps.Skid
open Selector NES World11.Accel

/-- Carry the raw position and packed speed to the wall handler if
one runs. Other memory and registers may change before the handler. -/
def BurstExit (rom : ROM) (raw w y z : Int) :=
  (y = raw ∧ z = w) ∨ ∃ t : CPU, coord t.ram = raw ∧ (velocity t.ram).units = w ∧
    ∀ test : Int → Int → Bool,
      check rom (fun m ↦ test (coord m) (velocity m).units) 36 0xdf4b t = test y z

/-- Land movement on an arbitrary ground or airborne update. -/
def BurstCall (rom : ROM) (x y v z : Int) (face next : Nat) (release : Prop := False)
    (observe : Frame → Input → Prop := fun _ _ ↦ True) :=
  ∃ (s : CPU) (reg : Byte) (f : Frame) (pad : Input) (buttons : Fin 4) (raw w : Int),
    f.Ready ∧ f.velocity.units = v ∧ f.face = face ∧
    velocity s.ram = f.base pad ∧ (s.ram 0x33).toNat = face ∧
    (s.ram 12).toNat = pad.mask.val ∧ (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    s.ram 0x70e = 0 ∧ coord s.ram = x ∧ 128*256 ≤ x ∧
    (∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t) ∧
    (256 ≤ v → limits s.ram = physics false (f.mode pad) f.fast false f.turn) ∧
    motion rom pad.air s reg (fun r _ ↦ decide
      ((r 0x33).toNat = next ∧ coord r = raw ∧ (velocity r).units = w)) = true ∧
    BurstExit rom raw w y z ∧ (release → 256 ≤ raw ∧ raw < y) ∧
    observe f pad

theorem BurstExit.cases (wall : ImpedeBlock rom) (exit : BurstExit rom raw w y z)
    (lo : -10240 ≤ w) :
    (y = raw ∧ z = w) ∨ (z ≤ 255 ∧
      ((w ≤ 255 ∧ y ≤ raw+256) ∨ y = (raw-256)%16777216)) := by
  rcases exit with direct | ⟨t,rfl,rfl,out⟩
  · exact .inl direct
  have range : -40 ≤ signedByte (velocity t.ram).speed := by
    unfold Velocity.units at lo
    omega
  have either : (y = coord t.ram ∧ z = (velocity t.ram).units) ∨ (0 ≤ z ∧ z ≤ 255) := by
    let test := fun p v ↦ decide ((p = coord t.ram ∧ v = (velocity t.ram).units) ∨
      (0 ≤ v ∧ v ≤ 255))
    have hit (a b c : Byte) : test (coord (blockSide (push t.ram a b) c))
        (velocity (blockSide (push t.ram a b) c)).units = true := by
      apply decide_eq_true
      right
      change 0 ≤ (0 : Int) + (t.ram 0x705).toNat ∧ (0 : Int) + (t.ram 0x705).toNat ≤ 255
      omega
    have idle (b : Byte) : test (coord (blockSide t.ram b)) (velocity (blockSide t.ram b)).units =
        true := decide_eq_true (.inl ⟨rfl,rfl⟩)
    apply of_decide_eq_true
    change test y z = true
    rw [← out test,wall]
    simp only [hit,idle,choose,ite_self]
  rcases either with same | ⟨nonneg,small⟩
  · exact .inl same
  have seen := out (fun p v ↦ decide (p = y ∧ v = z))
  rw [decide_eq_true (And.intro rfl rfl)] at seen
  have change := (fractionalExit wall t range nonneg small seen).2
  have position := out (fun p _ ↦ decide (p = y))
  rw [impede_position wall t range (fun p ↦ decide (p = y)),decide_eq_true rfl,
    decide_eq_true_eq] at position
  have bounds : 0 ≤ coord t.ram ∧ coord t.ram < 16777216 := by
    simp only [coord,PlayerX.position,HorizontalPosition.units]
    omega
  refine .inr ⟨small,?_⟩
  unfold Velocity.units
  unfold collisionCorrection at position
  repeat' split at position <;> omega

/-- A high approach must still be moving right after friction.
Clearing the speed on that move therefore costs a full pixel at
the wall. At a retained positive speed no correction was made. -/
theorem BurstCall.details (code : MotionCode rom) (wall : ImpedeBlock rom)
    (call : BurstCall rom x y v z face next release) :
    (4352 ≤ v → z < 2816 → z ≤ 255) ∧
    (release → v < 2816 ∧ z ≤ 255) ∧
    ∃ w : Int, Recovery.Step v w face next ∧ z ≤ max w 255 ∧
      (256 ≤ z → y-x ≤ 16*(z/256)) ∧
      (z ≤ 255 → w ≤ 6575 → y-x ≤ 256) ∧
      (z ≤ 255 → 2816 ≤ v → y-x ≤ max 0 (16*(w/256)-256)) := by
  obtain ⟨s,reg,f,pad,buttons,raw,w,ready,rfl,rfl,speed,faceEq,input,filtered,spring,
    start,margin,land,table,observed,exit,push,_⟩ := call
  have high := fastNext s f pad buttons ready speed land
  have fast := burstNext s f pad buttons ready speed land
  have low : -10240 ≤ w ∧ (2816 ≤ f.velocity.units → 256 ≤ w) ∧
      (4352 ≤ f.velocity.units → 2816 ≤ w) := by
    obtain ⟨p,h,t,_,eq⟩ := land
    have base := f.base_bounded pad ready
    rw [← speed] at base
    obtain ⟨right,range⟩ := nextSpeed_bounded pad.air s buttons base ⟨p,h,false,t,eq⟩
    have result := motion_facing code pad.air s reg buttons filtered right
      (fun q u d ↦ decide (d.toNat = next ∧ q.position.units = raw ∧ u.units = w))
    unfold coord at observed
    rw [result,decide_eq_true_eq] at observed
    rw [← observed.2.2]
    have bound : -40 ≤ signedByte (nextSpeed s.ram pad.air buttons).speed := range.1
    exact ⟨by unfold Velocity.units; omega,high,fast⟩
  obtain ⟨u,step,_,_,result⟩ :=
    motion_recovery code s reg f pad ready speed faceEq input buttons filtered spring land table
  unfold coord at observed start
  rw [result (fun p u g ↦ decide (g = next ∧ p = raw ∧ u.units = w)),
    decide_eq_true_eq,start] at observed
  obtain ⟨rfl,rfl,rfl⟩ := observed
  have cases := exit.cases wall low.1
  refine ⟨?_,?_,u.units,step,?_⟩
  · rcases cases with ⟨_,same⟩ | ⟨small,_⟩ <;> omega
  · intro last
    have := push last
    rcases cases with ⟨same,_⟩ | ⟨small,⟨slow,_⟩|back⟩ <;> omega
  rcases exit.cases wall low.1 with ⟨rfl,rfl⟩ | ⟨small,⟨slow,pos⟩|back⟩
  all_goals omega

theorem BurstCall.bound (code : MotionCode rom) (wall : ImpedeBlock rom)
    (call : BurstCall rom x y v z face next) :
    ∃ w : Int, Recovery.Step v w face next ∧ z ≤ max w 255 ∧
      (256 ≤ z → y-x ≤ 16*(z/256)) ∧
      (z ≤ 255 → w ≤ 6575 → y-x ≤ 256) ∧
      (z ≤ 255 → 2816 ≤ v → y-x ≤ max 0 (16*(w/256)-256)) := by
  exact (call.details code wall).2.2

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BurstCall.bound
#print axioms Speedrun.Warps.Skid.BurstCall.details
