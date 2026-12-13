import Speedrun.MotionBlock

namespace Speedrun.Selector
open NES World11.Accel

structure MotionCode (rom : ROM) : Prop where
  calls : MotionCalls rom
  friction : FrictionBlock rom
  entry : MoveEntry rom
  move : MoveBody rom

/-- Air skips friction on raw neutral input. A collision that masks out
both buttons still leaves a non-neutral call on the braking path. -/
def nextSpeed (m : RAM) (air : Bool) (buttons : Fin 4) :=
  if air ∧ m 12 = 0 then velocity m else (velocity m).friction (limits m) buttons

private theorem travel {rom : ROM} (code : MotionCode rom) (s : CPU) (x : Byte)
    (test : PlayerX → Velocity → Byte → Byte → Bool) :
    moveCheck rom s x (fun r _ => test (position r) (velocity r) (r 0x33) (r 0x703)) =
      test ((position s.ram).playerMove (velocity s.ram).speed (s.ram 0x70e).toFin).1
        (velocity s.ram) (s.ram 0x33) (s.ram 0x703) := by
  rw [move_model code.entry code.move]
  unfold finalRAM
  split
  · rfl
  · rename_i spring
    have nz : (s.ram 0x70e).toFin ≠ 0 := fun h => spring (BitVec.eq_of_toFin_eq h)
    simp only [velocity,PlayerX.playerMove,nz,↓reduceIte]

theorem motion_running {rom : ROM} (code : MotionCode rom)
    (air : Bool) (s : CPU) (x : Byte) (buttons : Fin 4)
    (filtered : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (right : (s.ram 0x456).toNat < 128) (test : PlayerX → Velocity → Byte → Byte → Bool) :
    let w := nextSpeed s.ram air buttons
    motion rom air s x (fun r _ => test (position r) (velocity r) (r 0x33) (r 0x703)) =
      test ((position s.ram).playerMove w.speed (s.ram 0x70e).toFin).1 w
        (facing s.ram air 0x33) (s.ram 0x703) := by
  rw [motion_calls code.calls]
  simp only [nextSpeed]
  split
  · rw [travel code]
    unfold facing
    split <;> rfl
  · have same (j : Nat) (h : j ≠ 0x33) : facing s.ram air j = s.ram j := by
      unfold facing
      split <;> simp [write,h]
    have mask' : (s.ram 12 &&& facing s.ram air 0x490).toNat = buttons.val := by
      rw [same _ (by decide)]; exact filtered
    have cap : (facing s.ram air 0x456).toNat < 128 := by
      rw [same _ (by decide)]; exact right
    rw [friction_model code.friction _ buttons _ mask' cap,travel code]
    unfold facing
    split <;> rfl

theorem motion_facing {rom : ROM} (code : MotionCode rom)
    (air : Bool) (s : CPU) (x : Byte) (buttons : Fin 4)
    (filtered : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (right : (s.ram 0x456).toNat < 128) (test : PlayerX → Velocity → Byte → Bool) :
    let w := nextSpeed s.ram air buttons
    motion rom air s x (fun r _ => test (position r) (velocity r) (r 0x33)) =
      test ((position s.ram).playerMove w.speed (s.ram 0x70e).toFin).1 w (facing s.ram air 0x33) := by
  exact motion_running code air s x buttons filtered right (fun p v d _ ↦ test p v d)

theorem motion_result {rom : ROM} (code : MotionCode rom)
    (air : Bool) (s : CPU) (x : Byte) (buttons : Fin 4)
    (filtered : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (right : (s.ram 0x456).toNat < 128) (test : PlayerX → Velocity → Bool) :
    let w := nextSpeed s.ram air buttons
    motion rom air s x (fun r _ => test (position r) (velocity r)) =
      test ((position s.ram).playerMove w.speed (s.ram 0x70e).toFin).1 w := by
  exact motion_facing code air s x buttons filtered right (fun p v _ ↦ test p v)

theorem nextSpeed_bounded (air : Bool) (s : CPU) (buttons : Fin 4)
    (bounded : (velocity s.ram).bounded false)
    (table : ∃ mode fast intro turn, limits s.ram = physics false mode fast intro turn) :
    (s.ram 0x456).toNat < 128 ∧ (nextSpeed s.ram air buttons).bounded false := by
  obtain ⟨mode,fast,intro,turn,p⟩ := table
  have cap : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [p]
    cases mode <;> cases intro <;> simp [physics] <;> decide
  have b : (nextSpeed s.ram air buttons).bounded false := by
    unfold nextSpeed
    split
    · exact bounded
    · rw [p]
      exact Velocity.friction_bounded _ _ _ _ _ _ _ bounded
  exact ⟨cap,b⟩

/-- Cap the position gain prior to collision correction. The lower
bound on the starting coordinate rules out a borrow through page 0. -/
theorem motion_cap {rom : ROM} (code : MotionCode rom)
    (air : Bool) (s : CPU) (x : Byte) (buttons : Fin 4)
    (filtered : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (bounded : (velocity s.ram).bounded false)
    (table : ∃ mode fast intro turn, limits s.ram = physics false mode fast intro turn)
    (left : 640 ≤ (position s.ram).position.units) :
    motion rom air s x (fun r _ =>
      decide ((position r).position.units - (position s.ram).position.units ≤ 640)) = true := by
  obtain ⟨cap,b⟩ := nextSpeed_bounded air s buttons bounded table
  rw [motion_result code air s x buttons filtered cap
    (fun r _ => decide (r.position.units - (position s.ram).position.units ≤ 640))]
  apply decide_eq_true
  apply PlayerX.playerMove_cap _ _ _ b.2
  have lo : -40 ≤ signedByte (nextSpeed s.ram air buttons).speed := b.1
  omega

/-- On an unobstructed opening call, compare the full packed velocity
and position with Frame.next, including the 24-bit wrap convention. -/
theorem motion_opening {rom : ROM} (code : MotionCode rom)
    (s : CPU) (x : Byte) (f : Frame) (i : Input)
    (speed : velocity s.ram = f.base i)
    (start : (position s.ram).position.units = f.x)
    (mask : (s.ram 12).toNat = i.mask.val)
    (clear : (s.ram 12 &&& s.ram 0x490) = s.ram 12)
    (spring : s.ram 0x70e = 0)
    (table : limits s.ram = physics false (f.mode i) f.fast false f.turn)
    (post : Int → Velocity → Bool) :
    motion rom i.air s x (fun r _ => post (position r).position.units (velocity r)) =
      post ((f.next i).x % 16777216) (f.next i).velocity := by
  have right : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [table]
    cases f.mode i <;> simp [physics] <;> decide
  have same : nextSpeed s.ram i.air i.mask = f.nextVelocity i := by
    have zero : s.ram 12 = 0 ↔ i.mask.val = 0 := by
      simp [← BitVec.toNat_inj,mask]
    simp only [nextSpeed,Frame.nextVelocity,zero,speed,table]
  rw [motion_result code i.air s x i.mask (by rw [clear,mask]) right
    (fun p v => post p.position.units v)]
  have units : (f.nextVelocity i).units / 256 = signedByte (f.nextVelocity i).speed := by
    unfold Velocity.units
    omega
  have result := ((position s.ram).move_correct (f.nextVelocity i).speed).1
  rw [HorizontalPosition.integrate_units,start,← units] at result
  simp only [same,spring,PlayerX.playerMove,show (0 : Byte).toFin = 0 by rfl,↓reduceIte,result]
  rfl

end Speedrun.Selector

#print axioms Speedrun.Selector.motion_cap
#print axioms Speedrun.Selector.motion_opening
#print axioms Speedrun.Selector.motion_running
