import Speedrun.ScoreTrace

namespace Speedrun.Selector.Graphics

/-- Credit for a fixed draw at offset $41 even with an empty queue. -/
def used (m : RAM) := max 65 (m 0x300).toNat

namespace Status

inductive Tag where
  | none | compared | small | doubled | evenY | prefixXY | length | savedLength
  | leading | loaded | blank
  | saved | loop | incremented | tested | suffixX (extra : Nat)
  deriving DecidableEq

def holds (tag : Tag) (m : RAM) (s : Index.Reg) : Prop :=
  let x := s.x.toNat
  let y := s.y.toNat
  let a := s.a.toNat
  let count := (m 3).toNat
  let u := used m
  match tag with
  | .none => True
  | .compared => s.carry = decide (6 ≤ a)
  | .small => a < 6
  | .doubled => a ≤ 10 ∧ a % 2 = 0
  | .evenY => y ≤ 10 ∧ y % 2 = 0
  | .prefixXY => x ≤ u ∧ y ≤ 10 ∧ y % 2 = 0
  | .length => x ≤ u ∧ 1 ≤ a ∧ a ≤ 6
  | .savedLength => x ≤ u ∧ 1 ≤ count ∧ count ≤ 6
  | .saved => (m 2).toNat ≤ u ∧ 1 ≤ count ∧ count ≤ 6
  | .loop => 1 ≤ count ∧ x + count ≤ u + 6
  | .incremented => 1 ≤ count ∧ x + count ≤ u + 7
  | .tested => s.zero = decide (count = 0) ∧ x + count ≤ u + 6
  | .suffixX k => x ≤ u + k
  | .leading => s.y = m 0x300
  | .loaded => y ≤ u ∧ (y = 5 → s.zero = false)
  | .blank => y ≤ u ∧ y ≠ 5

inductive Rule where
  | skip | cmp | bcs | pha | asl | tay | loadX | prefixXY | lookup | writeLength
  | saveLength | saveX | scratch | restore | digit | inx | iny | dec | bne
  | loadY | leading | branch | blank | replaceZero
  | finish | bump (k : Nat) | cursor
  deriving DecidableEq

def tags (taken : Bool) : Rule → Tag × Tag
  | .skip => (.none,.none)
  | .cmp => (.none,.compared)
  | .bcs => (.compared,if taken then .none else .small)
  | .pha => (.small,.small)
  | .asl => (.small,.doubled)
  | .tay => (.doubled,.evenY)
  | .loadX => (.evenY,.prefixXY)
  | .prefixXY => (.prefixXY,.prefixXY)
  | .lookup => (.prefixXY,.length)
  | .writeLength => (.length,.length)
  | .saveLength => (.length,.savedLength)
  | .saveX => (.savedLength,.saved)
  | .scratch => (.saved,.saved)
  | .restore => (.saved,.loop)
  | .digit => (.loop,.loop)
  | .inx => (.loop,.incremented)
  | .iny => (.incremented,.incremented)
  | .dec => (.incremented,.tested)
  | .bne => (.tested,if taken then .loop else .suffixX 6)
  | .finish => (.suffixX 6,.suffixX 6)
  | .bump k => (.suffixX k,.suffixX (k+1))
  | .cursor => (.suffixX 9,.none)
  | .loadY => (.none,.leading)
  | .leading => (.leading,.loaded)
  | .branch => (.loaded,if taken then .none else .blank)
  | .blank => (.blank,.blank)
  | .replaceZero => (.blank,.none)

def lengthAt (r : ROM) (y : Nat) := BitVec.ofNat 8 (r (0x8ef5 + y))

def table (r : ROM) := (List.range 6).all fun i =>
  let len := (lengthAt r (2*i)).toNat
  1 ≤ len && len ≤ 6

/-- Retain only the registers and RAM cells needed for the next step. -/
def Effect (r : ROM) (taken : Bool) (m : RAM) (s : Index.Reg) (n : RAM) (t : Index.Reg)
    (op : Rule) : Prop :=
  match op with
  | .skip | .cursor | .replaceZero => True
  | .loadY => t.y = m 0x300
  | .leading => t.y = s.y ∧ t.zero = decide ((m (0x2fb + s.y.toNat)).toNat = 0)
  | .branch => t.y = s.y ∧ s.zero = !taken
  | .blank => t.y = s.y
  | .cmp => t.a = s.a ∧ t.carry = decide (6 ≤ s.a.toNat)
  | .bcs => t.a = s.a ∧ s.carry = taken
  | .pha => t.a = s.a
  | .asl => t.a = s.a + s.a
  | .tay => t.y = s.a
  | .loadX => t.x = m 0x300 ∧ t.y = s.y
  | .prefixXY => t.x = s.x ∧ t.y = s.y
  | .lookup => t.x = s.x ∧ t.a = lengthAt r s.y.toNat
  | .writeLength => t.x = s.x ∧ t.a = s.a
  | .saveLength => t.x = s.x ∧ n 3 = s.a
  | .saveX => n 2 = s.x ∧ n 3 = m 3
  | .scratch => n 2 = m 2 ∧ n 3 = m 3
  | .restore => t.x = m 2 ∧ n 3 = m 3
  | .digit | .iny => t.x = s.x ∧ n 3 = m 3
  | .inx => t.x = s.x + 1 ∧ n 3 = m 3
  | .dec => t.x = s.x ∧ n 3 = m 3 - 1 ∧ t.zero = decide ((n 3).toNat = 0)
  | .bne => t.x = s.x ∧ n 3 = m 3 ∧ (taken = true → s.zero = false)
  | .finish => t.x = s.x
  | .bump _ => t.x = s.x + 1

set_option maxHeartbeats 800000 in
theorem sound (tab : table r = true) (h : holds (tags taken op).1 m s)
    (stable : op ≠ .skip → op ≠ .cursor → n 0x300 = m 0x300)
    (eff : Effect r taken m s n t op) : holds (tags taken op).2 n t := by
  have lookup (y : Nat) (hi : y ≤ 10) (even : y % 2 = 0) :
      1 ≤ (lengthAt r y).toNat ∧ (lengthAt r y).toNat ≤ 6 := by
    simp only [table,List.all_eq_true,List.mem_range,Bool.and_eq_true,decide_eq_true_eq] at tab
    simpa only [show 2 * (y / 2) = y by omega] using tab (y / 2) (by omega)
  cases op <;> simp [Effect,tags,holds,used] at h stable eff ⊢
  case bcs => cases taken <;> simp_all <;> omega
  case leading =>
    constructor
    · simp_all <;> omega
    simp_all
  case branch => cases taken <;> simp_all
  case bne => cases taken <;> simp_all <;> omega
  all_goals simp_all [BitVec.toNat_add,BitVec.toNat_sub] <;> try omega

end Status
end Speedrun.Selector.Graphics
