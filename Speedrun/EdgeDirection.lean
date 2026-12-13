import Speedrun.DeepGate

namespace Speedrun.Warps.WorldStore
open Skid Selector NES

/-- The transfer from the movement direction to the wall selector. -/
def FootDirection (rom : ROM) :=
  ∀ s : CPU, ∀ test : Byte → Bool,
    execute rom (.before 0xdf4b) (fun t ↦ test (t.ram 0)) 4 0xdd3d s 1 [] =
      test (s.ram 0x45)

/-- A movement call before a forward correction. Only the packed
position and speed byte need to survive until the direction update. -/
def EdgeAdder (rom : ROM) (x : Int) (u : CPU) :=
  ∃ (s : CPU) (reg : Byte) (air : Bool) (buttons : Fin 4),
    coord s.ram = x ∧ s.ram 0x70e = 0 ∧ (s.ram 0x456).toNat < 128 ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    motion rom air s reg (fun m _ ↦ decide
      (coord m = coord u.ram ∧ (velocity m).speed = (u.ram 0x57).toFin)) = true

private theorem EdgeAdder.units (code : MotionCode rom) (path : EdgeAdder rom x u) :
    coord u.ram =
      (x + 16*signedByte (velocity u.ram).speed) % 16777216 := by
  obtain ⟨s,reg,air,b,rfl,spring,cap,mask,seen⟩ := path
  unfold coord at seen ⊢
  rw [motion_result code air s reg b mask cap
    (fun p v ↦ decide (p.position.units = (position u.ram).position.units ∧
      v.speed = (u.ram 0x57).toFin)),decide_eq_true_eq] at seen
  obtain ⟨pos,speed⟩ := seen
  have eq := ((position s.ram).move_correct (nextSpeed s.ram air b).speed).1
  rw [HorizontalPosition.integrate_units,speed] at eq
  simp only [spring,PlayerX.playerMove,show (0 : Byte).toFin = 0 by rfl,↓reduceIte,speed] at pos
  rw [pos] at eq
  exact eq

/-- The second drift move either has a forward correction or
retains an ordinary movement direction. For a foot push on move
three, link that direction through the next direction update and
the foot selector. The input and facing bytes may change. -/
def EdgeDirection (rom : ROM) (x : Nat → Int) (a : Nat) :=
  OrdinaryEntry rom (x (a+3)) (x (a+4)) ∨ ForwardSide rom (x (a+4)) ∨
  ∃ (s t u p w : CPU),
    (ColumnPush rom (x (a+3)) ∨ ForwardSide rom (x (a+3)) ∨
      ∃ i raw v face next air, x (a+3) ≤ raw ∧
        Call rom i (x (a+2)) raw v (velocity t.ram).units face next air ∧
        run rom (.call 0xb14c 0xaf93) (fun m ↦ decide
          (m 0x45 = t.ram 0x45 ∧ (m 0x57 = t.ram 0x57 ∨ t.ram 0x57 = 0)))
            7 0xb141 s = true) ∧
    EdgeAdder rom (x (a+3)) u ∧ u.ram 0x45 = t.ram 0x45 ∧
    run rom (.call 0xb14c 0xaf93) (fun m ↦ m 0x45 == p.ram 0x45) 7 0xb141 u = true ∧
    execute rom (.before 0xdf4b) (fun m ↦ m.ram 0 == w.ram 0) 4 0xdd3d p 1 [] = true ∧
    coord w.ram = coord u.ram ∧ w.ram 0x57 = u.ram 0x57 ∧
    -40 ≤ signedByte (velocity w.ram).speed ∧ coord w.ram < x (a+4) ∧
    check rom (fun m ↦ decide (coord m = x (a+4))) 36 0xdf4b w = true

theorem EdgeDirection.excluded (code : DriftCode rom) (feet : ClearFeet rom)
    (transfer : FootDirection rom) (first : 17 ≤ x (a+3)-x (a+2))
    (before : x (a+3) < 469*256) (gain : 241 ≤ x (a+4)-x (a+3))
    (low : 469*256 ≤ x (a+4)) (high : x (a+4) < 470*256)
    (obs : EdgeDirection rom x a) : False := by
  rcases obs with plain | side |
    ⟨s,t,u,p,w,prior,adder,carry,two,copy,link,speed,range,push,wall⟩
  · have := plain.stopped code.pair code.entryFeet (by omega)
    omega
  · exact side.excluded code (by omega) (by omega)
  have rawMove := adder.units code.pair.movement
  rw [impede_position code.pair.wall w range (fun j ↦ decide (j = x (a+4))),
    decide_eq_true_eq] at wall
  have same : signedByte (velocity w.ram).speed = signedByte (velocity u.ram).speed := by
    simp [velocity,speed]
  have inside : 0 ≤ x (a+3) := by
    rcases adder with ⟨m,_,_,_,eq,_⟩
    rw [← eq]
    simp only [coord,position,PlayerX.position,HorizontalPosition.units]
    omega
  have rawBounds : coord u.ram = x (a+3) + 16*signedByte (velocity u.ram).speed := by
    have maxSpeed : signedByte (velocity u.ram).speed ≤ 127 := by
      unfold signedByte
      split <;> omega
    omega
  have stopped : signedByte (velocity u.ram).speed = 0 ∧ w.ram 0 ≠ 1 ∧ 468*256 ≤ x (a+3) := by
    simp only [collisionCorrection,beq_iff_eq] at wall
    repeat' split at wall
    all_goals refine ⟨by omega,?_,by omega⟩
    all_goals first | assumption | omega
  rcases prior with foot | early | ⟨_,raw,_,_,_,_,pos,move,one⟩
  · have := foot.bound code.pair.wall feet
    omega
  · exact early.excluded code (by omega) (by omega)
  have := (move.bounds code.pair.movement).2.1
  have right := positiveDirection code.pair.direction s t one (by omega)
  have zero : u.ram 0x57 = 0 := by
    have valid : ∀ b : Byte, signedByte b.toFin = 0 → b = 0 := by decide +kernel
    exact valid _ stopped.1
  rw [code.pair.direction] at two
  simp [choose,equal,zero,carry,right] at two
  rw [transfer p (fun b ↦ b == w.ram 0),beq_iff_eq] at copy
  exact stopped.2.1 (copy.symm.trans two.symm)

#print axioms EdgeDirection.excluded
end Speedrun.Warps.WorldStore
