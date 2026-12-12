import Std

namespace Speedrun.NES.Movement

abbrev Byte := BitVec 8

def adc (a b : Byte) (carry : Bool) : BitVec 9 :=
  a.zeroExtend 9 + b.zeroExtend 9 + (if carry then 1 else 0)

/-- The two carry chains of tools/movement.sv. -/
def circuit (speed fraction limit : Byte) (amount : BitVec 10) (add : Bool)
    (position : BitVec 24) : BitVec 41 :=
  let lo := amount.setWidth 8
  let hi := (amount >>> 8).setWidth 8
  let f := adc fraction (if add then lo else ~~~lo) (!add)
  let s := adc speed (if add then hi else ~~~hi) f.msb
  let cmp := adc (s.setWidth 8) (~~~limit) true
  let clipped := if cmp[7] == add then s.setWidth 8 else limit
  let whole := clipped.sshiftRight 4
  let sub := adc (position.setWidth 8) (clipped <<< 4) false
  let pixel := adc (position.extractLsb' 8 8) whole sub.msb
  let page := adc (position.extractLsb' 16 8) (if whole.msb then 255 else 0) pixel.msb
  f.setWidth 8 ++ clipped.signExtend 9 ++ page.setWidth 8 ++ pixel.setWidth 8 ++ sub.setWidth 8

def spec (speed fraction limit : Byte) (amount : BitVec 10) (add : Bool)
    (position : BitVec 24) : BitVec 41 :=
  let v := (speed ++ fraction).signExtend 17
  let change := amount.zeroExtend 17
  let raw := if add then v + change else v - change
  let q := raw.extractLsb' 8 9
  let bound := limit.signExtend 9
  let expected := if (if add then bound.slt q else q.slt bound) then bound else q
  raw.setWidth 8 ++ expected ++ (position + (expected.signExtend 24 <<< 4))

theorem correct (speed fraction limit : Byte) (amount : BitVec 10) (add : Bool)
    (position : BitVec 24)
    (range : (-48 : Byte).sle speed && speed.sle 48)
    (cap : if add then (1 : Byte).sle limit && limit.sle 48
           else (-48 : Byte).sle limit && limit.sle (-1)) :
    circuit speed fraction limit amount add position =
    spec speed fraction limit amount add position := by
  unfold circuit spec adc
  cases add <;> simp only [Bool.false_eq_true, ↓reduceIte] at cap ⊢ <;> bv_decide

-- From rest, cross a page in each direction with and without clipping.
example : circuit 0 0 2 1023 true 0x03fff0 = (255#8 ++ 2#9 ++ 0x040010#24) := by decide
example : circuit 0 0 4 512 true 0x03fff0 = (0#8 ++ 2#9 ++ 0x040010#24) := by decide
example : circuit 0 0 253 1023 false 0x040010 = (1#8 ++ 509#9 ++ 0x03ffe0#24) := by decide
example : circuit 0 0 252 512 false 0x040010 = (0#8 ++ 510#9 ++ 0x03fff0#24) := by decide

end Speedrun.NES.Movement

#print axioms Speedrun.NES.Movement.correct
