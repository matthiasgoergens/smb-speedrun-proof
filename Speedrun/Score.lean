import Speedrun.IndexTrace

namespace Speedrun.Selector.Score
open Index

inductive Mark where
  | none | player | initial | digit | lower | branch | vine
  deriving DecidableEq

def holds (tag : Mark) (s : Reg) : Prop :=
  let x := s.x.toNat
  let y := s.y.toNat
  match tag with
  | .none => True
  | .player => x ≤ 1
  | .initial => 11 ≤ y ∧ y ≤ 29
  | .digit => x ≤ 5 ∧ x + 6 ≤ y ∧ y ≤ 29
  | .lower => x ≤ 5 ∧ x + 5 ≤ y ∧ y ≤ 28
  | .branch => s.negative = true ∨ (x ≤ 4 ∧ x + 6 ≤ y ∧ y ≤ 28)
  | .vine => y ≤ 83

inductive Change where
  | forget | hold | player | lookup (lo hi : Byte) | five | dey | dex | bpl | vine

/-- Keep precisely the instructions needed for the two table lookups,
the loop counter and the vine sprite list. Other X/Y updates forget
the score invariant. Only a taken BPL needs the sign flag. -/
def change (r : ROM) (p q : Nat) : Change :=
  let addr := r (p+1) + 256 * r (p+2)
  match r p with
  | 0xae => if addr = 0x753 then .player else .forget
  | 0xbc => if 0x8000 ≤ addr && addr < 0xffff then
      .lookup (BitVec.ofNat 8 (r addr)) (BitVec.ofNat 8 (r (addr+1))) else .forget
  | 0xa2 => if r (p+1) = 5 then .five else .forget
  | 0xac => if addr = 0x398 then .vine else .forget
  | 0x88 => .dey
  | 0xca => .dex
  | 0x10 => if q != p+2 then .bpl else .forget
  | _ => if (op r p q).x == .hold && (op r p q).y == .hold then .hold else .forget

def Update (c : Change) (m : RAM) (s t : Reg) : Prop :=
  match c with
  | .forget => True
  | .hold => t.x = s.x ∧ t.y = s.y
  | .player => t.x = m 0x753
  | .lookup lo hi => s.x.toNat ≤ 1 → t.y = if s.x = 0 then lo else hi
  | .five => t.x = 5 ∧ t.y = s.y
  | .dey => t.x = s.x ∧ t.y = s.y - 1
  | .dex => t.x = s.x - 1 ∧ t.y = s.y ∧ t.negative = t.x.msb
  | .bpl => s.negative = false ∧ t.x = s.x ∧ t.y = s.y
  | .vine => t.y = m 0x398

def digitStart (b : Byte) := 11 ≤ b.toNat && b.toNat ≤ 29

def output (c : Change) (tag : Mark) : Mark :=
  match c with
  | .forget => .none
  | .hold => if tag = .branch then .none else tag
  | .player => .player
  | .lookup lo hi =>
    if tag == .player && digitStart lo && digitStart hi then .initial else .none
  | .five => if tag = .initial then .digit else .none
  | .dey => if tag = .digit then .lower else .none
  | .dex => if tag = .lower then .branch else .none
  | .bpl => if tag = .branch then .digit else .none
  | .vine => .vine

theorem sound (c : Change) (player : (m 0x753).toNat ≤ 1)
    (vine : c = .vine → (m 0x398).toNat ≤ 83)
    (upd : Update c m s t) (h : holds tag s) : holds (output c tag) t := by
  cases c with
  | forget => trivial
  | hold =>
    obtain ⟨x,y⟩ := upd
    cases tag <;> simp_all [holds,output]
  | player => change t.x.toNat ≤ 1; exact (show t.x = m 0x753 from upd).symm ▸ player
  | vine => change t.y.toNat ≤ 83; exact (show t.y = m 0x398 from upd).symm ▸ vine rfl
  | lookup lo hi =>
    simp only [output]
    split
    · rename_i ok
      simp [digitStart] at ok
      rcases ok with ⟨⟨rfl,a⟩,b⟩
      have y := (show s.x.toNat ≤ 1 → _ from upd) h
      simp only [holds,y]
      split <;> assumption
    · trivial
  | five =>
    obtain ⟨x,y⟩ := upd
    cases tag <;> simp [output,holds,x,y] at h ⊢ <;> omega
  | dey =>
    obtain ⟨x,y⟩ := upd
    cases tag <;> simp [output,holds,x,y] at h ⊢ <;> omega
  | dex =>
    obtain ⟨x,y,neg⟩ := upd
    have flag : ∀ v : Byte, v.toNat = 0 → (v-1).msb = true := by decide +kernel
    by_cases zero : s.x.toNat = 0
    · cases tag <;> simp [output,holds,neg,x]; exact .inl (flag s.x zero)
    cases tag <;> simp [output,holds,x,y] at h ⊢ <;> omega
  | bpl =>
    obtain ⟨sign,x,y⟩ := upd
    cases tag <;> simp [output,holds,sign,x,y] at h ⊢ <;> omega

end Speedrun.Selector.Score
