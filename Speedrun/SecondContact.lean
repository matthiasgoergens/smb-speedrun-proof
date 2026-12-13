import Speedrun.SecondReset

namespace Speedrun.Warps.Skid
open Selector NES

/-- Observe the second movement and the following wall call. Link
only position and packed speed across intervening code. In particular
there is no assumption about which side the foot probes select. -/
def SecondContact (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int) :=
  (∃ before after air raw, DriftMotion rom (v 0) (v 1) before after air raw) ∧
  ∃ (s : CPU) (reg : Byte) (buttons : Fin 4) (air : Bool) (m : RAM) (u : CPU),
    ((velocity s.ram).units = v 1 ∨ (air = false ∧ (velocity s.ram).units = 0)) ∧
    coord s.ram = x (b+1) ∧ s.ram 0x70e = 0 ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    (∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t) ∧
    (∀ post : RAM → Bool, motion rom air s reg (fun r _ ↦ post r) = post m) ∧
    coord u.ram = coord m ∧ velocity u.ram = velocity m ∧
    check rom (fun n ↦ decide (coord n = x (b+2) ∧ (velocity n).units = v 2))
      36 0xdf4b u = true

private theorem SecondContact.travel (code : MotionCode rom) (wall : ImpedeBlock rom)
    (start : 0 ≤ v 0 ∧ v 0 ≤ 255) (contact : SecondContact rom x b v)
    (slow : 0 ≤ v 2 ∧ v 2 ≤ 255) :
    ∃ z : Int, -912 ≤ z ∧ z ≤ 1167 ∧ z % 256 = v 2 ∧
      (x (b+2) = ((x (b+1) + 16*(z/256)) % 16777216 + 256) % 16777216 ∨
       x (b+2) = ((x (b+1) + 16*(z/256)) % 16777216 - 256) % 16777216) := by
  obtain ⟨⟨_,_,_,_,first⟩,s,reg,buttons,air,m,u,entry,pos,spring,filter,land,run,atX,atV,exit⟩ :=
    contact
  have second : DriftMotion rom (v 1) (velocity m).units (s.ram 0x700) (m 0x700) air (s.ram 12) :=
    ⟨s,reg,buttons,m,entry,rfl,rfl,filter,land,run,.inl (decide_eq_true ⟨rfl,rfl⟩)⟩
  have bound := twoMoves code wall start first second
  have range : -40 ≤ signedByte (velocity u.ram).speed := by
    rw [atV]
    unfold Velocity.units at bound
    omega
  obtain ⟨force,move⟩ := fractionalExit wall u range slow.1 slow.2 exit
  rw [atV] at force
  rw [atX] at move
  refine ⟨_,bound.1,bound.2,force,?_⟩
  obtain ⟨p,h,t,_,table⟩ := land
  have cap : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [table]
    cases p <;> cases h <;> cases t <;> decide
  have out := run (fun n ↦ decide ((position n).position.units = coord m ∧ (velocity n).speed = (velocity m).speed))
  rw [motion_result code air s reg buttons filter cap
    (fun q w ↦ decide (q.position.units = coord m ∧ w.speed = (velocity m).speed))] at out
  obtain ⟨distance,speed⟩ := of_decide_eq_true (out.trans (decide_eq_true ⟨rfl,rfl⟩))
  simp only [spring,PlayerX.playerMove,show (0 : Byte).toFin = 0 by rfl,↓reduceIte,
    (PlayerX.move_correct _ _).1,HorizontalPosition.integrate_units] at distance
  have byte : (velocity m).units / 256 = signedByte (velocity m).speed := by
    unfold Velocity.units
    omega
  unfold coord at pos
  rw [speed,pos,← byte] at distance
  rwa [distance]

/-- A left push would give a net advance even at the most negative
reachable speed. A right push would lose too much distance or force.
Only a positive speed byte can survive a second wall call. -/
theorem secondContact (code : MotionCode rom) (wall : ImpedeBlock rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576) (endpt : b+26 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (seq : Sequence rom x b v f air) (contact : SecondContact rom x b v) :
    256 ≤ v 2 := by
  apply Int.le_of_not_gt
  intro low
  obtain ⟨_,_,enough,force,_,fast,_⟩ :=
    secondReset code wall room short endpt candidate opening seq (by omega)
  have r := seq.trace code wall
  have third : v 3 ≤ max (v 2) 0 + 456 := (r.step 2 (by decide)).gain
  obtain ⟨z,lo,hi,frac,move⟩ := contact.travel code wall (seq.start wall) (by omega)
  have start := r.start
  have gain : v 1 ≤ max (v 0) 0 + 456 := (r.step 0 (by decide)).gain
  have first : x (b+1) - x b ≤ max 0 (16*(v 1/256)) := r.move 0 (by decide)
  have second : x (b+2) - x (b+1) ≤ max 0 (16*(v 2/256)) := r.move 1 (by decide)
  have cap := Offsets.mono room.cap (Nat.zero_le (b+1)) (by omega)
  have := room.start
  unfold Offsets.lost at cap
  have margin : 128*256 ≤ x (b+1) := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,h,_⟩ := seq.calls 1 (by decide)
    exact h
  have pushes := candidate.1.2.1
  unfold slip at enough force
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.secondContact
