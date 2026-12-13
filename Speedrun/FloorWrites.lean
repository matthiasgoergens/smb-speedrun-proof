import Speedrun.FloorStop
import Speedrun.TimerWrites

namespace Speedrun.Warps.Skid.PadMotion.Sites.FloorWrites
open Selector TimerWrites

/-- The unindexed stores, STA absolute X/Y, and all their RAM
mirrors. Keep overlapping decodes even in data. -/
def store (op : Nat) := op ∈ [0x8c,0x8d,0x8e,0x99,0x9d]

instance (op : Nat) : Decidable (store op) := by unfold store; infer_instance

def review (pc w : Nat) :=
  let b := w/256
  let k := (0x68d + 2048 - b%2048)%2048
  match width (w%256) with
  | none => true
  | some hi =>
    !decide (store (w%256)) || b ≥ 8192 || hi < k ||
      (pc == 0x9d7b && w == 0x1dc69d) || (pc == 0x9d7f && w == 0x1dc99d)

abbrev Audit (ps : List Nat) := auditPages review 0x8000 ps = true

theorem aliasStore (audit : Audit ps) (read : fetch ps i = some w)
    (mode : width (w%256) = some hi) (index : k ≤ hi)
    (internal : (w/256+k)%65536 < 8192)
    (hit : (w/256+k)%65536%2048 = 0x68d) (plain : store (w%256)) :
    (0x8000+i = 0x9d7b ∧ k = 199) ∨ (0x8000+i = 0x9d7f ∧ k = 196) := by
  have byte : hi ≤ 255 := by
    unfold width at mode
    split at mode <;> simp_all only [Option.some.injEq,reduceCtorEq] <;> omega
  have size := small read
  have result := verified audit read
  simp only [review,mode,decide_eq_true plain,Bool.not_true,Bool.false_or,
    Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at result
  omega

/-- Overapproximate documented memory shifts, rotations with
either carry, increments and decrements. -/
def changes (b : Byte) : List Byte :=
  [b+1,b-1,b <<< 1,(b <<< 1)+1,b >>> 1,(b >>> 1)+128]

def avoids (b : Byte) : Nat → Bool
  | 0 => b != 0x54
  | k+1 => b != 0x54 && (changes b).all (fun v ↦ avoids v k)

set_option maxHeartbeats 8000000 in
theorem empty : avoids 0 5 = true := by decide +kernel

/-- Six operations suffice in this relaxed model, irrespective
of whether their instruction addresses can follow one another. -/
theorem six : (128 : Byte) ∈ changes 0 ∧ (64 : Byte) ∈ changes 128 ∧
    (160 : Byte) ∈ changes 64 ∧ (80 : Byte) ∈ changes 160 ∧
    (168 : Byte) ∈ changes 80 ∧ (0x54 : Byte) ∈ changes 168 := by decide +kernel

/-- Count only read-modify-write instructions which actually hit
the physical floor byte. The two possible plain stores require
a bound only on their specific aliasing indices. Other writes
include parser steps, zero-page, stack, and indirect stores which
preserve or clear the cell. -/
inductive Trace (ps : List Nat) (m : RAM) : RAM → Nat → Prop
  | start : Trace ps m m 0
  | other : Trace ps m n r → NoRefill n t → Trace ps m t r
  | absolute (prev : Trace ps m n r) (read : fetch ps i = some w)
      (mode : width (w%256) = some hi) (index : k ≤ hi)
      (internal : (w/256+k)%65536 < 8192)
      (address : a = (w/256+k)%65536%2048)
      (first : 0x8000+i = 0x9d7b → k ≠ 199)
      (second : 0x8000+i = 0x9d7f → k ≠ 196)
      (update : ¬store (w%256) → b ∈ changes (n a)) :
      Trace ps m (write n a b) (if a = 0x68d then r+1 else r)

private theorem emptyShort (h : k ≤ 5) : avoids 0 k = true := by
  have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 := by omega
  rcases this with rfl|rfl|rfl|rfl|rfl|rfl
  case inr.inr.inr.inr.inr => exact empty
  all_goals decide +kernel

theorem Trace.safe (audit : Audit ps) (trace : Trace ps m n r)
    (gap : m 0x68d = 0) (few : r ≤ 5) : avoids (n 0x68d) (5-r) = true := by
  induction trace with
  | start => rw [gap]; exact empty
  | other _ effect ih =>
    rcases effect with clear|same
    · rw [clear]; exact emptyShort (by omega)
    rw [same]; exact ih few
  | @absolute n r i w hi k a b prev read mode index internal address first second update ih =>
    by_cases hit : a = 0x68d
    · rw [ite_eq_left hit] at few ⊢
      have step := update (fun plain ↦ by
        have := aliasStore audit read mode index internal (address.symm.trans hit) plain
        omega)
      rw [hit] at step ⊢
      have last := ih (by omega)
      rw [show 5-r = 5-(r+1)+1 by omega,avoids,Bool.and_eq_true] at last
      simpa only [write,↓reduceIte] using List.all_eq_true.mp last.2 b step
    rw [ite_eq_right hit] at few ⊢
    simpa [write,Ne.symm hit] using ih few

theorem Trace.noRefill (audit : Audit ps) (trace : Trace ps m n r) (few : r ≤ 5)
    (layout : Draw.Layout rom) (before : Draw.HistoryTo rom 11 m)
    (after : Draw.HistoryTo rom 11 n) : NoRefill m n := by
  have tile {t : RAM} (h : Draw.HistoryTo rom 11 t) : t 0x68d = 0 ∨ t 0x68d = 0x54 :=
    h.cell layout (i := 11) (v := 84) (by decide) (by decide) rfl
  rcases tile after with gap|solid
  · exact .inl gap
  rcases tile before with gap|old
  · have ok := trace.safe audit gap few
    rw [solid] at ok
    generalize 5-r = k at ok
    cases k <;> simp [avoids] at ok
  exact .inr (solid.trans old.symm)

end Speedrun.Warps.Skid.PadMotion.Sites.FloorWrites
#print axioms Speedrun.Warps.Skid.PadMotion.Sites.FloorWrites.Trace.noRefill
#print axioms Speedrun.Warps.Skid.PadMotion.Sites.FloorWrites.aliasStore
#print axioms Speedrun.Warps.Skid.PadMotion.Sites.FloorWrites.empty
