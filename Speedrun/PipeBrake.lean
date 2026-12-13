import Speedrun.SkidCPU

namespace Speedrun.Warps.Skid
open Selector NES World11.Accel Offsets

/-- At a positive displacement we can read the speed byte from
travel. Inside the walk range braking by more than 416 needs a
ground turn to Right, leaving the next adder undoubled. -/
theorem Call.brake (code : MotionCode rom) (call : Call rom i x y v w face next air)
    (progress : x < y) :
    y-x = 16*(w/256) ∧ (2816 ≤ v → v < 6144 →
      v-w ≤ 456 ∧ (face = 1 → v-w ≤ 228) ∧ (next ≠ 1 → v-w ≤ 416)) := by
  obtain ⟨s,reg,f,pad,buttons,ready,rfl,rfl,_,speed,faceEq,raw,filter,spring,
    start,margin,⟨p,h,t,land,physicsEq⟩,table,rfl,observed⟩ := call
  have right : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [physicsEq]
    cases p <;> cases h <;> cases t <;> decide
  unfold coord at observed start
  rw [motion_facing code pad.air s reg buttons filter right
    (fun q u d ↦ decide (d.toNat = next ∧
      ((q.position.units = y ∧ u.units = w) ∨ (y ≤ x ∧ w ≤ 255)))),decide_eq_true_eq] at observed
  obtain ⟨rfl,⟨pos,rfl⟩|⟨_,_⟩⟩ := observed
  case inr => omega
  constructor
  · let z := nextSpeed s.ram pad.air buttons
    have units : z.units / 256 = signedByte z.speed := by unfold Velocity.units; omega
    simp only [spring,PlayerX.playerMove,show (0 : Byte).toFin = 0 by rfl,↓reduceIte] at pos
    rw [(PlayerX.move_correct _ _).1,HorizontalPosition.integrate_units,start] at pos
    change (x + 16*signedByte z.speed) % 16777216 = y at pos
    change y-x = 16*(z.units/256)
    have range : -128 ≤ signedByte z.speed ∧ signedByte z.speed ≤ 127 := by
      unfold signedByte
      split <;> omega
    omega
  intro lo hi
  have base : f.base pad = f.velocity := by
    have mag : 11 ≤ f.magnitude := by unfold Frame.magnitude; omega
    simp [Frame.base,Frame.skid,show ¬ f.magnitude < 11 by omega]
  unfold nextSpeed
  rw [speed,base]
  split
  · omega
  rw [table (by omega)]
  have dry : f.mode pad ≠ .swim := by
    unfold Frame.mode
    repeat' split
    all_goals decide
  let q := physics false (f.mode pad) f.fast false f.turn
  have adj (add : Bool) : f.velocity.units - (f.velocity.adjust q add).units ≤ q.adder := by
    have limits : -40 ≤ signedByte q.left ∧ signedByte q.left < 0 ∧
        24 ≤ signedByte q.right ∧ signedByte q.right ≤ 40 ∧ q.adder ≤ 456 := by
      unfold q
      cases mode : f.mode pad <;> cases f.fast <;> cases f.turn <;> first | contradiction | decide
    have h := f.velocity.adjust_exact q add (by unfold Velocity.units at lo hi; omega)
      (by omega) (by omega) (by omega)
    cases add <;> simp only [Velocity.units,Bool.false_eq_true,↓reduceIte] at h lo hi ⊢ <;> omega
  have loss : f.velocity.units - (f.velocity.friction q buttons).units ≤ q.adder := by
    unfold Velocity.friction
    split
    · split
      · omega
      exact adj _
    exact adj _
  unfold q at loss
  have size : (physics false (f.mode pad) f.fast false f.turn).adder ≤ 456 := by
    cases f.mode pad <;> cases f.fast <;> cases f.turn <;> decide
  have dir := ready.2 (by omega)
  refine ⟨by omega,?_,?_⟩
  · intro face
    have small : (physics false (f.mode pad) f.fast false f.turn).adder ≤ 228 := by
      rw [show f.turn = false by simp [Frame.turn,dir,face]]
      cases f.mode pad <;> cases f.fast <;> decide
    omega
  intro away
  have walk : f.mode pad = .walk := by
    unfold Frame.mode
    split
    · simp [show ¬ 25 ≤ f.magnitude by unfold Frame.magnitude; omega]
    split
    · rename_i ground run
      simp [facing,ground,← BitVec.toNat_inj,raw,run.1,dir,write] at away
    rfl
  have small : (physics false (f.mode pad) f.fast false f.turn).adder ≤ 416 := by
    rw [walk]
    cases f.fast <;> cases f.turn <;> decide
  omega

def BrakeCalls (rom : ROM) (x : Nat → Int) (a : Nat) :=
  ∃ (v : Nat → Int) (f : Nat → Nat) (air : Nat → Bool),
    ∀ i, 1 ≤ i → i < 6 →
      Call rom i (x (a+i)) (x (a+i+1)) (v i) (v (i+1)) (f i) (f (i+1)) (air i)

/-- To get within one speed byte of the relaxed braking envelope,
the final call must turn from another facing to Right and remove
at least 449 packed units. -/
theorem brakeTurn (code : MotionCode rom) (brake : Window x a 6 stop)
    {v : Nat → Int} {f : Nat → Nat} {air : Nat → Bool}
    (calls : ∀ i, 1 ≤ i → i < 6 →
      Call rom i (x (a+i)) (x (a+i+1)) (v i) (v (i+1)) (f i) (f (i+1)) (air i))
    (cheap : lost x (a+6) < lost x a + 1968) :
    lost x a + 1952 ≤ lost x (a+6) ∧ f 5 ≠ 1 ∧ f 6 = 1 ∧
      449 ≤ v 5 - v 6 ∧ 4088 ≤ v 6 ∧ v 6 ≤ 4095 := by
  unfold lost at cheap
  have s0 : x (a+1) - x a ≤ 384 := brake 0 (by decide)
  have s1 : x (a+2) - x (a+1) ≤ 368 := brake 1 (by decide)
  have s2 : x (a+3) - x (a+2) ≤ 336 := brake 2 (by decide)
  have s3 : x (a+4) - x (a+3) ≤ 304 := brake 3 (by decide)
  have s4 : x (a+5) - x (a+4) ≤ 272 := brake 4 (by decide)
  have s5 : x (a+6) - x (a+5) ≤ 240 := brake 5 (by decide)
  have h1 := (calls 1 (by decide) (by decide)).brake code (by simp only [Nat.add_assoc,Nat.reduceAdd]; omega)
  have h2 := (calls 2 (by decide) (by decide)).brake code (by simp only [Nat.add_assoc,Nat.reduceAdd]; omega)
  have h3 := (calls 3 (by decide) (by decide)).brake code (by simp only [Nat.add_assoc,Nat.reduceAdd]; omega)
  have h4 := (calls 4 (by decide) (by decide)).brake code (by simp only [Nat.add_assoc,Nat.reduceAdd]; omega)
  have h5 := (calls 5 (by decide) (by decide)).brake code (by simp only [Nat.add_assoc,Nat.reduceAdd]; omega)
  simp only [Nat.reduceAdd, Nat.add_assoc] at *
  have a2 := h2.2 (by omega) (by omega)
  have a3 := h3.2 (by omega) (by omega)
  have a4 := h4.2 (by omega) (by omega)
  have a5 := h5.2 (by omega) (by omega)
  have second : v 2 < 5888 := by omega
  have third : 5376 ≤ v 3 := by omega
  unfold lost
  omega

theorem pipeBrake (code : MotionCode rom) (brake : Window x a 6 stop)
    (calls : BrakeCalls rom x a) : lost x a + 1952 ≤ lost x (a+6) := by
  obtain ⟨v,f,air,calls⟩ := calls
  by_cases cheap : lost x (a+6) < lost x a + 1968
  · exact (brakeTurn code brake (v := v) (f := f) (air := air) calls cheap).1
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.pipeBrake
#print axioms Speedrun.Warps.Skid.brakeTurn
