import Speedrun.MotionCap

namespace Speedrun.Selector
open NES

def blockSide (m : RAM) (side : Byte) :=
  write m 0x490 (mask (side ^^^ 255) (m 0x490))

def push (m : RAM) (low high : Byte) :=
  let pixel := arithmetic low (m 0x86) true false
  let page := arithmetic (m 0x6d) high true pixel.2
  let stopped := write (write (write m 0x785 16) 0x57 0) 0 high
  write (write stopped 0x86 pixel.1) 0x6d page.1

/-- $DF4B through RTS, including the direction bit cleared on exit. -/
def ImpedeBlock (rom : ROM) : Prop :=
  ∀ (s : CPU) (post : RAM → Bool),
    check rom post 36 0xdf4b s =
      let m := s.ram
      let side := m 0 - 1
      choose (inv (equal side 0))
        (choose (inv (m 0x57 - 1).msb) (post (blockSide m 2))
          (post (blockSide (push m 1 0) 2)))
        (choose (m 0x57 - 0).msb (post (blockSide m (side+1)))
          (post (blockSide (push m 255 255) (side+1))))

def coord (m : RAM) := (position m).position.units

private theorem push_units (m : RAM) (low high : Byte) :
    coord (push m low high) =
      (coord m + 256 * (low.toNat + 256 * (high.toNat : Int))) % 16777216 := by
  let frac := (m 0x400).toNat
  let pixel := arithmetic low (m 0x86) true false
  let page := arithmetic (m 0x6d) high true pixel.2
  change 256 * (256 * (page.1.toNat : Int) + pixel.1.toNat) + frac = _
  simp only [page,pixel,frac,arithmetic,coord,position,PlayerX.position,HorizontalPosition.units,
    BitVec.val_toFin,↓reduceIte,BitVec.toNat_ofNat,Bool.toNat_false]
  have bit (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp only [bit,decide_eq_true_eq]
  split <;> omega

private theorem coord_range (m : RAM) : 0 ≤ coord m ∧ coord m < 16777216 := by
  simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin]
  omega

private theorem compare (v : Byte) (range : -40 ≤ signedByte v.toFin) :
    ((v-0).msb = true ↔ signedByte v.toFin < 0) ∧
    (inv (v-1).msb = true ↔ 0 < signedByte v.toFin) := by
  revert v
  decide +kernel

theorem impede_position {rom : ROM} (code : ImpedeBlock rom)
    (s : CPU) (range : -40 ≤ signedByte (velocity s.ram).speed) (test : Int → Bool) :
    check rom (fun m => test (coord m)) 36 0xdf4b s =
      test ((coord s.ram + collisionCorrection (signedByte (velocity s.ram).speed)
        (s.ram 0 == 1)) % 16777216) := by
  have dir : inv (equal (s.ram 0 - 1) 0) = true ↔ s.ram 0 ≠ 1 := by
    generalize s.ram 0 = b
    revert b
    decide +kernel
  obtain ⟨neg,pos⟩ := compare (s.ram 0x57) range
  have leave (m : RAM) (b : Byte) : coord (blockSide m b) = coord m := rfl
  have within := coord_range s.ram
  rw [code]
  simp only [leave,choose,dir,neg,pos,push_units,collisionCorrection,beq_iff_eq,velocity,
    show (0 : Byte).toNat = 0 by rfl,show (1 : Byte).toNat = 1 by rfl,
    show (255 : Byte).toNat = 255 by rfl]
  repeat' split
  all_goals first | contradiction | congr 1; omega

/-- A fractional, non-negative exit speed cannot come from either
pass-through branch. Recover both the correction and the force. -/
theorem fractionalExit (code : ImpedeBlock rom) (s : CPU)
    (range : -40 ≤ signedByte (velocity s.ram).speed) (lo : 0 ≤ w) (hi : w ≤ 255)
    (seen : check rom (fun m ↦ decide (coord m = y ∧ (velocity m).units = w))
      36 0xdf4b s = true) :
    (velocity s.ram).units % 256 = w ∧
    (y = (coord s.ram + 256) % 16777216 ∨ y = (coord s.ram - 256) % 16777216) := by
  obtain ⟨neg,pos⟩ := compare (s.ram 0x57) range
  have keep (n : RAM) (b : Byte) : velocity (blockSide n b) = velocity n := rfl
  have same (n : RAM) (b : Byte) : coord (blockSide n b) = coord n := rfl
  have reset (a b : Byte) :
      (velocity (push s.ram a b)).units = (velocity s.ram).units % 256 := by
    change (0 : Int) + (s.ram 0x705).toNat = _
    simp only [velocity,Velocity.units,BitVec.val_toFin]
    omega
  rw [code] at seen
  simp only [choose,keep,same,reset,push_units,neg,pos,show (0:Byte).toNat = 0 by rfl,
    show (1:Byte).toNat = 1 by rfl,show (255:Byte).toNat = 255 by rfl] at seen
  repeat' split at seen
  all_goals
    obtain ⟨atY,atW⟩ := of_decide_eq_true seen
    simp only [velocity,Velocity.units,BitVec.val_toFin] at *
    omega

/-- Full horizontal projection when the caller selects the right wall.
The collision clears Right even if the player is already moving away. -/
theorem right_wall {rom : ROM} (code : ImpedeBlock rom) (s : CPU)
    (test : Int → Int → Bool → Bool) :
    check rom (fun m => test (coord m) (velocity m).units ((m 0x490 &&& 1) == 0))
        36 0xdf4b (s.store 0 1) =
      let x := coord s.ram
      let v := (velocity s.ram).units
      if v < 0 then test x v true else test ((x-256)%16777216) (v%256) true := by
  have blocked (m : RAM) : ((blockSide m 1 0x490 &&& 1) == 0) = true := by
    unfold blockSide mask
    change (((254 : Byte) &&& m 0x490 &&& 1) == 0) = true
    generalize m 0x490 = b
    revert b
    decide +kernel
  have sign (b : Byte) : (b-0).msb = true ↔ signedByte b.toFin < 0 := by
    revert b
    decide +kernel
  have left : (s.ram 0x57-0).msb = true ↔ (velocity s.ram).units < 0 := by
    rw [sign]
    simp only [velocity,Velocity.units,BitVec.val_toFin]
    omega
  let m := (s.store 0 1).ram
  rw [code]
  simp only [show (s.store 0 1).ram 0 = 1 by rfl, show (1:Byte)-1+1 = 1 by decide]
  change choose (inv (equal ((1:Byte)-1) 0)) _ (choose (s.ram 0x57 - 0).msb
    (test (coord s.ram) (velocity s.ram).units ((blockSide m 1 0x490 &&& 1) == 0))
    (test (coord (push m 255 255)) ((0 : Int) + (s.ram 0x705).toNat)
      ((blockSide (push m 255 255) 1 0x490 &&& 1) == 0))) = _
  have speed : (velocity s.ram).units % 256 = (s.ram 0x705).toNat := by
    simp only [velocity,Velocity.units,BitVec.val_toFin]
    omega
  have pos : coord (push m 255 255) = (coord s.ram - 256)%16777216 := by
    rw [push_units,show coord m = coord s.ram by rfl,show (255 : Byte).toNat = 255 by rfl]
    omega
  simp only [show inv (equal ((1:Byte)-1) 0) = false by simp [inv,equal],choose,
    Bool.false_eq_true,↓reduceIte,left,blocked,pos,speed,Int.zero_add]

/-- The left wall pushes right when the signed speed byte is
nonpositive. This starts a new freeze with the old force byte. -/
theorem left_push (code : ImpedeBlock rom) (s : CPU)
    (range : -40 ≤ signedByte (velocity s.ram).speed)
    (slow : (velocity s.ram).units ≤ 255)
    (test : Int → Int → Byte → Bool) :
    check rom (fun m ↦ test (coord m) (velocity m).units (m 0x785))
        36 0xdf4b (s.store 0 2) =
      test ((coord s.ram+256)%16777216) ((velocity s.ram).units%256) 16 := by
  have no : inv (s.ram 0x57 - 1).msb ≠ true := by
    intro h
    have pos := (compare (s.ram 0x57) range).2.mp h
    simp only [velocity,Velocity.units,BitVec.val_toFin] at slow
    omega
  let m := (s.store 0 2).ram
  have speed : (velocity s.ram).units % 256 = (s.ram 0x705).toNat := by
    simp only [velocity,Velocity.units,BitVec.val_toFin]
    omega
  have pos : coord (push m 1 0) = (coord s.ram+256)%16777216 := by
    rw [push_units,show coord m = coord s.ram by rfl]
    rfl
  rw [code]
  simp only [show (s.store 0 2).ram 0 = 2 by rfl,
    show inv (equal ((2:Byte)-1) 0) = true by simp [inv,equal],choose,↓reduceIte,
    show (s.store 0 2).ram 0x57 = s.ram 0x57 by rfl,no,Bool.false_eq_true]
  rw [speed,← pos]
  change test (coord (push m 1 0)) (0 + (s.ram 0x705).toNat : Int) 16 = _
  rw [Int.zero_add]

/-- A correction can add a pixel only at nonpositive speed. Account
for both 24-bit wraps. A starting margin of 640 suffices since a
negative speed can never receive a negative correction. -/
private theorem corrected_cap (p : PlayerX) (speed spring : Fin 256) (side : Bool)
    (lo : -40 ≤ signedByte speed) (hi : signedByte speed ≤ 40)
    (left : 640 ≤ p.position.units) :
    ((p.playerMove speed spring).1.position.units + collisionCorrection (signedByte speed) side)
      % 16777216 - p.position.units ≤ 640 := by
  have eq := (p.move_correct speed).1
  rw [HorizontalPosition.integrate_units] at eq
  have bound : p.position.units < 16777216 := by
    simp only [PlayerX.position,HorizontalPosition.units]
    omega
  unfold PlayerX.playerMove collisionCorrection
  cases side <;> simp only [Bool.false_eq_true,↓reduceIte] <;> repeat' split
  all_goals try simp only
  all_goals omega

/-- Inspect the output at the next collision handler. Other RAM and
registers may have changed between movement and collision. -/
theorem motion_impede_cap {rom : ROM} (code : MotionCode rom) (impede : ImpedeBlock rom)
    (air : Bool) (s t : CPU) (x : Byte) (buttons : Fin 4)
    (filtered : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (bounded : (velocity s.ram).bounded false)
    (table : ∃ mode fast intro turn, limits s.ram = physics false mode fast intro turn)
    (left : 640 ≤ coord s.ram)
    (same : ∀ test : Int → Int → Bool,
      motion rom air s x (fun r _ => test (coord r) (signedByte (velocity r).speed)) =
        test (coord t.ram) (signedByte (velocity t.ram).speed)) :
    check rom (fun m => decide (coord m - coord s.ram ≤ 640)) 36 0xdf4b t = true := by
  obtain ⟨cap,b⟩ := nextSpeed_bounded air s buttons bounded table
  let w := nextSpeed s.ram air buttons
  let pos := ((position s.ram).playerMove w.speed (s.ram 0x70e).toFin).1.position.units
  let matchOut := fun (j v : Int) => decide (j = pos ∧ v = signedByte w.speed)
  have ok := motion_result code air s x buttons filtered cap
    (fun r u => matchOut r.position.units (signedByte u.speed))
  have eq : matchOut (coord t.ram) (signedByte (velocity t.ram).speed) = true := by
    rw [← same matchOut]
    exact ok.trans (decide_eq_true ⟨rfl,rfl⟩)
  obtain ⟨posEq,velEq⟩ := of_decide_eq_true eq
  have lo : -40 ≤ signedByte (velocity t.ram).speed := by rw [velEq]; exact b.1
  rw [impede_position impede t lo (fun j => decide (j - coord s.ram ≤ 640)),posEq,velEq]
  exact decide_eq_true (corrected_cap _ _ _ _ b.1 b.2 left)

end Speedrun.Selector

#print axioms Speedrun.Selector.impede_position
#print axioms Speedrun.Selector.motion_impede_cap
#print axioms Speedrun.Selector.fractionalExit
