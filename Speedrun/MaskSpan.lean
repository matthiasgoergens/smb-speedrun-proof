import Speedrun.TimerWrites

namespace Speedrun.Warps.MaskSpan
open Selector TimerWrites

abbrev target (base k : Nat) : Prop :=
  (base+k)%65536 < 8192 ∧ (base+k)%65536%2048 = 0x490

/-- Offset limits only apply near the mask. The remaining possible
short-index aliases near the end of the cartridge are listed separately. -/
def limit (base : Nat) : Nat :=
  if base%2048 ≤ 0x400 then 144 else if base%2048 < 0x46b then 80 else 19

def index (base : Nat) := (0x490 + 2048 - base%2048)%2048

def known (pc w : Nat) :=
  (pc == 0x9145 && w == 0x0490ce) || (pc == 0xdc8e && w == 0x04908d) ||
  (pc == 0xdf87 && w == 0x04908d) || (pc == 0xf61d && w == 0x048d9d) ||
  (pc == 0xfa74 && w == 0x04841e) || (pc == 0xfc3d && w == 0x1c831e) ||
  (pc == 0xfdf1 && w == 0x04849d)

/-- Include unaligned instructions, RAM mirrors and data. -/
def review (pc w : Nat) :=
  match width (w%256) with
  | none => true
  | some hi =>
    let base := w/256
    base ≥ 8192 || hi < index base || limit base ≤ index base ||
      known pc w

abbrev Audit (ps : List Nat) := auditPages review 0x8000 ps = true

theorem locations (audit : Audit ps) (read : fetch ps i = some w)
    (mode : width (w%256) = some hi) (bound : k ≤ hi) (hit : target (w/256) k) :
    limit (w/256) ≤ k ∨ known (0x8000+i) w = true := by
  have size := small read
  have byte : hi ≤ 255 := by
    unfold width at mode
    split at mode <;> simp_all only [Option.some.injEq,reduceCtorEq] <;> omega
  have exactIndex : w/256 < 8192 ∧ k = index (w/256) := by
    unfold target at hit
    unfold index
    omega
  have h := verified audit read
  rw [review,mode] at h
  simp only [Bool.or_eq_true,decide_eq_true_eq] at h
  rcases h with h | site
  · omega
  exact .inr site

/-- Between contact and the next motion call there is no new room
initialisation, background mask reset or execution of the four data
sites. Indirect writes use the resolved address. An intervening
wall may further restrict the mask. -/
inductive Span (ps : List Nat) : Byte → Byte → Prop
  | start (v) : Span ps v v
  | indirect {v old} (prev : Span ps v old) (address : Nat)
      (safe : ¬ target address 0) : Span ps v old
  | store {v old i w hi k value} (prev : Span ps v old)
      (read : fetch ps i = some w) (complete : i+2 < 32768)
      (mode : width (w%256) = some hi) (bound : k ≤ hi)
      (bounded : w/256 < 8192 → 0x391 ≤ w/256%2048 → w/256%2048 ≤ 0x490 → k < limit (w/256))
      (ordinary : 0x8000+i ≠ 0x9145 ∧ 0x8000+i ≠ 0xdc8e ∧
        0x8000+i ≠ 0xf61d ∧ 0x8000+i ≠ 0xfdf1 ∧
        0x8000+i ≠ 0xfa74 ∧ 0x8000+i ≠ 0xfc3d)
      (wall : 0x8000+i = 0xdf87 → ∃ mask : Byte, value = old &&& mask) :
      Span ps v (if decide ((w/256+k)%65536 < 8192 ∧ (w/256+k)%65536%2048 = 0x490)
        then value else old)

theorem Span.keep {bit : Byte} (audit : Audit ps) (trace : Span ps v w)
    (clear : v &&& bit = 0) : w &&& bit = 0 := by
  induction trace with
  | start => exact clear
  | indirect _ _ _ ih => exact ih
  | @store old i w hi k value prev read complete mode bound bounded ordinary wall ih =>
    have prior := ih
    split
    · rename_i h
      have hit : target (w/256) k := of_decide_eq_true h
      rcases locations audit read mode bound hit with large | site
      · have size := small read
        have byte : hi ≤ 255 := by
          unfold width at mode
          split at mode <;> simp_all only [Option.some.injEq,reduceCtorEq] <;> omega
        unfold target at hit
        have := bounded (by omega) (by omega) (by omega)
        omega
      · simp only [known,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at site
        obtain ⟨m,rfl⟩ := wall (by omega)
        rw [BitVec.and_comm old,BitVec.and_assoc,prior]
        exact BitVec.and_zero
    exact prior

end Speedrun.Warps.MaskSpan
#print axioms Speedrun.Warps.MaskSpan.Span.keep
