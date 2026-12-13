import Speedrun.ReleasePrice

namespace Speedrun.Warps.Skid
open Selector NES

/-- The speed just after movement matters here. A later collision
can reset it while leaving the saved magnitude untouched. -/
def SlowMove (rom : ROM) (before after : Byte) (air : Bool) (raw : Byte) :=
  ∃ (s : CPU) (reg : Byte) (buttons : Fin 4),
    s.ram 0x700 = before ∧ s.ram 12 = raw ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧ (s.ram 0x456).toNat < 128 ∧
    motion rom air s reg (fun m _ ↦ decide (m 0x700 = after ∧ magnitude (m 0x57) < 25)) = true

theorem SlowMove.coast (code : MotionCode rom) (move : SlowMove rom before after air raw)
    (high : 25 ≤ after) : air = true ∧ raw = 0 ∧ before = after := by
  obtain ⟨s,reg,buttons,rfl,rfl,filter,cap,seen⟩ := move
  have travel (t : CPU) :
      moveCheck rom t reg (fun m _ ↦ decide (m 0x700 = after ∧ magnitude (m 0x57) < 25)) =
        decide (t.ram 0x700 = after ∧ magnitude (t.ram 0x57) < 25) := by
    rw [move_model code.entry code.move]
    unfold finalRAM
    split <;> rfl
  rw [motion_calls code.calls] at seen
  split at seen
  · rename_i coast
    dsimp only at seen
    rw [travel,decide_eq_true_eq] at seen
    exact ⟨coast.1,coast.2,by simpa [facing,coast.1] using seen.1⟩
  have same (j : Nat) (h : j ≠ 0x33) : facing s.ram air j = s.ram j := by
    unfold facing
    split <;> simp [write,h]
  have mask : (s.ram 12 &&& facing s.ram air 0x490).toNat = buttons.val := by
    rw [same _ (by decide)]; exact filter
  have right : (facing s.ram air 0x456).toNat < 128 := by
    rw [same _ (by decide)]; exact cap
  rw [friction_model code.friction _ buttons _ mask right,travel,decide_eq_true_eq] at seen
  have fresh (m : RAM) (v : Velocity) : saveVelocity m v 0x700 = magnitude (saveVelocity m v 0x57) :=
    rfl
  have eq := seen.1
  dsimp only at eq
  rw [fresh] at eq
  exact False.elim ((show ¬ after < 25 by simpa using high) (eq ▸ seen.2))

/-- Any consecutive stretch of slow horizontal calls leading to
the high first speed must carry the same stale magnitude throughout. -/
theorem staleRun (code : MotionCode rom) (select : Selector.Selector rom)
    (saved : Nat → Byte) (air : Nat → Bool) (raw : Nat → Byte)
    (moves : ∀ i < n, SlowMove rom (saved i) (saved (i+1)) (air i) (raw i))
    (release : AirSelection rom (saved n) w) (fast : 672 ≤ w) :
    ∀ i < n, air i = true ∧ raw i = 0 ∧ saved i = saved n := by
  have high := release.high code select fast
  clear release
  induction n with
  | zero => intros; omega
  | succ n ih =>
    obtain ⟨flying,neutral,eq⟩ := (moves n (by omega)).coast code high
    intro i hi
    by_cases last : i = n
    · subst i
      exact ⟨flying,neutral,eq⟩
    rw [← eq]
    exact ih (fun j hj ↦ moves j (by omega)) (eq.symm ▸ high) i (by omega)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.staleRun
