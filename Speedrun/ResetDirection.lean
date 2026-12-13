import Speedrun.GroundSelector

namespace Speedrun.Warps.Skid
open Selector NES

/-- Record the direction entering the second move and its optional
animation call. No freshness condition on $0700 or pad restriction. -/
def ResetAnimation (rom : ROM) (m : RAM) :=
  m 0x45 ≠ 3 ∨
    (Animation rom ∧ ∃ (entry : CPU) (out : RAM),
      entry.ram 0x45 ≠ 3 ∧ (∀ post, check rom post 30 0xb58f entry = post out) ∧
      m 0x45 = out 0x45 ∧ velocity m = velocity out)

theorem ResetAnimation.zero (path : ResetAnimation rom m) (bothDir : m 0x45 = 3) :
    velocity m = ⟨0,0⟩ := by
  rcases path with other | ⟨anim,s,out,start,seen,dir,same⟩
  · exact absurd bothDir other
  have proof := anim s.ram s.a s.y s.zero s.carry s.negative _ _ _ _ rfl rfl rfl rfl
  rw [seen] at proof
  simp only [both,equal,Bool.and_eq_true,beq_iff_eq] at proof
  obtain ⟨_,d,speed,force⟩ := proof
  rw [dir,d] at bothDir
  rw [same,velocity,speed,force]
  split at bothDir
  · rename_i skid
    rw [ite_eq_left skid,ite_eq_left skid]
    rfl
  contradiction

/-- A positive or negative speed byte can set the movement direction
to 1 or 2. Otherwise allow the previous direction to persist. A wall
may clear the high speed byte while preserving the low byte. -/
def SecondDirection (rom : ROM) (v : Int) (dir : Byte) :=
  dir ≠ 3 ∨
    ∃ (s : CPU) (reg : Byte) (air : Bool) (buttons : Fin 4),
      dir = s.ram 0x45 ∧ ResetAnimation rom s.ram ∧
      (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
      (∃ p h t, limits s.ram = physics false p h false t) ∧
      motion rom air s reg (fun m _ ↦ decide ((velocity m).units % 256 = v % 256)) = true

theorem SecondDirection.normal (code : MotionCode rom) (path : SecondDirection rom v dir)
    (lo : 248 ≤ v) (hi : v ≤ 255) : dir ≠ 3 := by
  intro opposed
  rcases path with other | ⟨s,reg,air,buttons,rfl,before,mask,⟨p,h,t,table⟩,seen⟩
  · contradiction
  have clear := before.zero opposed
  have cap : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [table]
    cases p <;> cases h <;> cases t <;> decide
  rw [motion_result code air s reg buttons mask cap
    (fun _ w ↦ decide (w.units % 256 = v % 256)),decide_eq_true_eq] at seen
  simp only [nextSpeed,clear,table] at seen
  have small : ∀ (p : Pace) (h t : Bool) (b : Fin 4),
      ((Velocity.mk 0 0).friction (physics false p h false t) b).units % 256 ≤ 228 := by
    intro pace
    cases pace <;> decide
  split at seen
  · rw [show (Velocity.mk 0 0).units = 0 by decide] at seen
    omega
  have := small p h t buttons
  omega

/-- Link only the direction and selected limits between the two calls.
Allow a direction trace instead of any restriction on skid speed. -/
def GroundSelection (rom : ROM) (v : Nat → Int) (f : Nat → Nat) :=
  Selector.Selector rom ∧
  ∃ (entry : CPU) (out : RAM) (s : CPU) (reg : Byte) (buttons : Fin 4),
    entry.ram 0x74e ≠ 0 ∧ entry.ram 0x1d = 0 ∧ entry.ram 0xe ≠ 7 ∧
    (∀ post, check rom post 48 0xb51c entry = post out) ∧
    limits s.ram = limits out ∧ s.ram 12 = entry.ram 12 ∧
    (s.ram 12).toNat < 4 ∧
    0 ≤ (velocity s.ram).units ∧ (velocity s.ram).units ≤ 255 ∧
    ((OpposedRun entry.ram → (velocity s.ram).units ≤ 247) ∨
      SecondDirection rom (v 2) (entry.ram 0x45)) ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    motion rom false s reg (fun m _ ↦ decide
      ((velocity m).units = v 3 ∧ (m 0x33).toNat = f 3)) = true

theorem GroundSelection.reset (code : MotionCode rom) (path : GroundSelection rom v f)
    (low : 248 ≤ v 2) (slow : v 2 ≤ 255) : ResetGround rom v f := by
  obtain ⟨select,entry,out,s,reg,b,land,ground,play,seen,table,dir,raw,lo,hi,limit,mask,obs⟩ := path
  obtain ⟨phys,need⟩ := groundTable select entry out land ground play seen
  refine ⟨s,reg,b,lo,hi,?_,raw,mask,by rw [table]; exact phys,obs⟩
  rw [table,dir]
  intro both
  by_cases big : 448 < (limits out).adder
  · have run := need both big
    rcases limit with bound | history
    · exact .inl (bound run)
    exact False.elim (history.normal code low slow run.2.1)
  exact .inr (by omega)

#print axioms GroundSelection.reset
end Speedrun.Warps.Skid
