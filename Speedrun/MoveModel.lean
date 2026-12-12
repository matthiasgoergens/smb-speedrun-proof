import Speedrun.MoveBlock

namespace Speedrun.Selector
open NES

def position (m : RAM) : PlayerX :=
  ⟨(m 0x6d).toFin, (m 0x86).toFin, (m 0x400).toFin⟩

private theorem splitSpeed (v : Byte) :
    (loShift v).toNat = 16 * v.toNat % 256 ∧
    (hiShift v).toNat = v.toNat / 16 ∧
    (hiShift v ||| 240).toNat = v.toNat / 16 + 240 := by
  revert v
  decide +kernel

private theorem extension (v : Byte) :
    inv (v - 0).msb = true ↔ v.toNat < 128 := by
  revert v
  decide +kernel

private theorem adc (a b : Byte) (carry : Bool) :
    let result := arithmetic a b true carry
    let sum := a.toNat + b.toNat + carry.toNat
    result.1.toNat = sum % 256 ∧ result.2.toNat = sum / 256 := by
  simp only [arithmetic,↓reduceIte,BitVec.toNat_ofNat]
  constructor
  · trivial
  have bit (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp only [bit,decide_eq_true_eq]
  repeat' split
  all_goals omega

private theorem rotate (c : Bool) :
    (BitVec.ofNat 8 c.toNat).getLsbD 0 = c ∧
    (BitVec.ofNat 8 c.toNat).toNat = c.toNat := by
  cases c <;> decide

def moved (m : RAM) (p : PlayerX) :=
  write (write (write m 0x400 ⟨p.fraction⟩) 0x86 ⟨p.pixel⟩) 0x6d ⟨p.page⟩

def scratch (m : RAM) (d e : Byte) :=
  write (write (write m 1 (loShift (m 0x57))) 0 d) 2 e

private theorem tail (m : RAM) (d e : Byte) (post : MoveTest)
    (delta : d.toNat = if (m 0x57).toNat / 16 < 8 then (m 0x57).toNat / 16
      else (m 0x57).toNat / 16 + 240)
    (ext : e.toNat = if d.toNat < 128 then 0 else 255) :
    let result := (position m).move (m 0x57).toFin
    moveTail m d e post = post (moved (scratch m d e) result.1) ⟨result.2⟩ := by
  simp only [moveTail,Nat.zero_add,moved,scratch,PlayerX.move,position,BitVec.val_toFin,
    ← delta,← ext,← (splitSpeed (m 0x57)).1,(rotate _).1]
  congr 1
  · congr 1
    · congr 1
      · apply BitVec.eq_of_toNat_eq
        rw [(adc _ _ _).1,(adc _ _ _).2]
        rfl
    · apply BitVec.eq_of_toNat_eq
      rw [(adc _ _ _).1,(adc _ _ _).2,(adc _ _ _).2]
      rfl
  · apply BitVec.eq_of_toNat_eq
    rw [(adc _ _ _).1,(rotate _).2,(adc _ _ _).2]
    rfl

def moveOutput (m : RAM) (p : PlayerX) :=
  let high := hiShift (m 0x57)
  let d := if high.toNat < 8 then high else high ||| 240
  let e := if d.toNat < 128 then 0 else 255
  moved (scratch m d e) p

private theorem body (m : RAM) (post : MoveTest) :
    let result := (position m).move (m 0x57).toFin
    moveBody m post = post (moveOutput m result.1) ⟨result.2⟩ := by
  have select (d : Byte) (hd : d.toNat = if (m 0x57).toNat / 16 < 8
      then (m 0x57).toNat / 16 else (m 0x57).toNat / 16 + 240) :
      let result := (position m).move (m 0x57).toFin
      choose (inv (d - 0).msb) (moveTail m d 0 post) (moveTail m d 255 post) =
      post (moved (scratch m d (if d.toNat < 128 then 0 else 255)) result.1) ⟨result.2⟩ := by
    simp only [choose,extension]
    split <;> exact tail _ _ _ _ hd (by split <;> first | contradiction | rfl)
  obtain ⟨_,high,sign⟩ := splitSpeed (m 0x57)
  have cmp : inv (ge (hiShift (m 0x57)) 8) = true ↔ (hiShift (m 0x57)).toNat < 8 := by
    simp [inv,ge,BitVec.le_def]
  unfold moveBody moveOutput
  dsimp only
  rw [choose]
  simp only [cmp]
  split
  · exact select _ (by rw [high]; split <;> omega)
  · exact select _ (by rw [sign]; split <;> omega)

def finalRAM (m : RAM) (p : PlayerX) :=
  if m 0x70e = 0 then moveOutput m p else m

theorem move_model {rom : ROM} (entry : MoveEntry rom) (code : MoveBody rom)
    (s : CPU) (x : Byte) (post : MoveTest) :
    let result := (position s.ram).playerMove (s.ram 0x57).toFin (s.ram 0x70e).toFin
    moveCheck rom s x post = post (finalRAM s.ram result.1) ⟨result.2⟩ := by
  have branch := entry 41 s x post
  unfold moveCheck
  rw [branch]
  by_cases spring : s.ram 0x70e = 0
  · rw [spring]
    simp only [choose,inv,equal,beq_self_eq_true,Bool.not_true,Bool.false_eq_true,↓reduceIte,CPU.lda,show 41+1=42 by rfl]
    rw [code,body]
    simp only [finalRAM,spring,↓reduceIte]
    rfl
  · have nz : (s.ram 0x70e).toFin ≠ 0 := fun h => spring (BitVec.eq_of_toFin_eq h)
    simp only [choose,inv,equal,finalRAM,PlayerX.playerMove,nz,spring,↓reduceIte]
    simp only [Bool.not_eq_true',beq_eq_false_iff_ne,spring,ne_eq,not_false_eq_true,↓reduceIte]

end Speedrun.Selector

#print axioms Speedrun.Selector.move_model
