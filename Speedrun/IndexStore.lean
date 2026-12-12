import Speedrun.IndexFacts

namespace Speedrun.Selector.Index
open BlockWrites

inductive Source where
  | x | y | direct | external (max : Nat)

/-- The only remaining address assumptions are for the two VRAM
writers, status digits, vine list and indirect block-buffer stores.
Keep the VRAM and vine endpoints below the live slot at $03EE. -/
def source (r : ROM) (p : Nat) : Source :=
  match r p with
  | 0x91 => .external 510
  | 0x94 | 0x95 | 0x99 | 0x9d | 0xde | 0xfe =>
    if p ≤ 0x8b02 then .external 227
    else if p ≤ 0x8f55 then .external 233
    else if p = 0x8f75 then .external 40
    else if p = 0xb93e then .external 83
    else if p = 0xbc43 then .external 242
    else if r p = 0x99 then .y else .x
  | _ => .direct

def Offset (src : Source) (s : Reg) (k : Nat) : Prop :=
  match src with
  | .x => k = s.x.toNat
  | .y => k = s.y.toNat
  | .direct => k = 0
  | .external hi => k ≤ hi

def upper (src : Source) (b : Bounds) : Nat :=
  match src with
  | .x => b.x
  | .y => if b.y = .any then 255 else 8
  | .direct => 0
  | .external hi => hi

private theorem offset_sound (h : Fits b m s) (idx : Offset src s k) :
    k ≤ upper src b := by
  have hy := h.2.1
  cases src <;> simp [Offset,upper] at idx ⊢
  · exact idx ▸ h.1
  · subst k
    cases eq : b.y <;> simp [eq,holds] at hy ⊢ <;> omega
  · exact idx
  · exact idx

def value (r : ROM) (p : Nat) (s : Reg) (free : Byte) : Byte :=
  match r p with
  | 0x86 => s.x
  | 0x8d => s.a
  | _ => free

def afterStore (r : ROM) (b : Bounds) (p q a : Nat) : Bounds :=
  let c := next b (op r p q)
  if a = 8 then {c with saved := b.x} else c

def safeStore (r : ROM) (b : Bounds) (p a : Nat) :=
  let hi := upper (source r p) b
  hi ≤ width r p &&
    (8 < a || a + hi < 8 || (a == 8 && hi == 0 && r p == 0x86)) &&
    (0x3ee < a || a + hi < 0x3ee ||
      (a == 0x3ee && hi == 0 && r p == 0x8d && b.a ≤ 1))

theorem store_sound {r : ROM} {p q a k : Nat} {s free : Reg} {v : Byte}
    (guard : (op r p q).taken = true → s.zero = false)
    (h : Fits b m s) (idx : Offset (source r p) s k)
    (ok : safeStore r b p a = true) :
    k ≤ width r p ∧ Fits (afterStore r b p q a)
      (write m (a+k) (value r p s v)) (advance (op r p q) m s free) := by
  have hk := offset_sound h idx
  have adv := next_sound (op r p q) m s free guard h
  simp only [safeStore,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
  obtain ⟨⟨w,saved⟩,slot⟩ := ok
  refine ⟨Nat.le_trans hk w,?_⟩
  have hl : (write m (a+k) (value r p s v) 0x3ee).toNat ≤ 1 := by
    rcases slot with outside | ⟨⟨⟨eq,z⟩,code⟩,bound⟩
    · have ne : 0x3ee ≠ a+k := by omega
      simpa [write,ne] using h.2.2.2.2
    · have zero : k = 0 := by omega
      simpa [write,eq,zero,value,code] using Nat.le_trans h.2.2.1 bound
  unfold afterStore
  split
  · rename_i eq
    rcases saved with outside | ⟨⟨_,z⟩,code⟩
    · omega
    have zero : k = 0 := by omega
    refine ⟨adv.1,adv.2.1,adv.2.2.1,?_,hl⟩
    simpa [write,eq,zero,value,code] using h.1
  · have ne : 8 ≠ a+k := by omega
    refine ⟨adv.1,adv.2.1,adv.2.2.1,?_,hl⟩
    simpa [write,ne] using adv.2.2.2.1

end Speedrun.Selector.Index
