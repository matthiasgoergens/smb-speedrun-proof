import Speedrun.BlockWrites

namespace Speedrun.Selector.Index
open BlockWrites

structure Reg where
  x : Byte
  y : Byte
  a : Byte
  zero : Bool
  negative : Bool
  carry : Bool

inductive X where
  | hold | slot | saved | five | any
  deriving DecidableEq
inductive Y where
  | hold | eight | dec | cmp | any
  deriving DecidableEq
inductive A where
  | slot | toggle | any
  deriving DecidableEq

structure Op where
  x : X
  y : Y
  a : A
  taken : Bool

/-- Only the listed loads and arithmetic need precise values.
All other writes to a tracked register can supply arbitrary bytes. -/
def op (r : ROM) (p q : Nat) : Op :=
  let code := r p
  let arg := r (p+1)
  let slot := arg + 256 * r (p+2) == 0x3ee
  let x := match code with
    | 0xae => if slot then X.slot else .any
    | 0xa6 => if arg = 8 then X.saved else .any
    | 0xa2 => if arg = 5 then X.five else .any
    | 0xbe | 0xaa | 0xca | 0xe8 => X.any
    | _ => X.hold
  let y := match code with
    | 0xa0 => if arg = 8 then Y.eight else .any
    | 0x88 => Y.dec
    | 0xc0 => if arg = 5 then Y.cmp else .hold
    | 0xa4 | 0xac | 0xb4 | 0xbc | 0xa8 | 0xc8 => Y.any
    | _ => Y.hold
  let a := match code with
    | 0xad => if slot then A.slot else .any
    | 0x49 => if arg = 1 then A.toggle else .any
    | _ => A.any
  ⟨x,y,a,code == 0xd0 && q != p+2⟩

def advance (o : Op) (m : RAM) (s free : Reg) : Reg :=
  let x := match o.x with
    | .hold => s.x
    | .slot => m 0x3ee
    | .saved => m 8
    | .five => 5
    | .any => free.x
  let y := match o.y with
    | .hold | .cmp => s.y
    | .eight => 8
    | .dec => s.y - 1
    | .any => free.y
  let a := match o.a with
    | .slot => m 0x3ee
    | .toggle => s.a ^^^ 1
    | .any => free.a
  ⟨x,y,a,if o.y = .cmp then s.y == 5 else free.zero,free.negative,free.carry⟩

inductive Range where
  | any | small | scan | dec | tested
  deriving DecidableEq

def holds (b : Range) (s : Reg) : Prop :=
  match b with
  | .any => True
  | .small => s.y.toNat ≤ 8
  | .scan => 6 ≤ s.y.toNat ∧ s.y.toNat ≤ 8
  | .dec => 5 ≤ s.y.toNat ∧ s.y.toNat ≤ 7
  | .tested => 5 ≤ s.y.toNat ∧ s.y.toNat ≤ 7 ∧ s.zero = (s.y == 5)

def nextY (b : Range) (y : Y) (taken : Bool) : Range :=
  match y with
  | .eight => .scan
  | .any => .any
  | .dec => if b = .scan then .dec else .any
  | .cmp => if b = .dec then .tested else .any
  | .hold => if b = .tested then (if taken then .scan else .small) else b

theorem y_sound (o : Op) (m : RAM) (s free : Reg)
    (guard : o.taken = true → s.zero = false)
    (known : holds b s) : holds (nextY b o.y o.taken) (advance o m s free) := by
  have decr : ∀ y : Byte, 6 ≤ y.toNat → y.toNat ≤ 8 →
      5 ≤ (y-1).toNat ∧ (y-1).toNat ≤ 7 := by decide +kernel
  have test : ∀ y : Byte, (y == 5) = false → y.toNat ≠ 5 := by decide +kernel
  cases o with
  | mk x y a taken =>
    cases y <;> cases b <;> cases taken <;> simp_all [holds,nextY,advance] <;> first | omega | grind

structure Bounds where
  x : Nat := 255
  y : Range := .any
  a : Nat := 255
  saved : Nat := 255

def Fits (b : Bounds) (m : RAM) (s : Reg) : Prop :=
  s.x.toNat ≤ b.x ∧ holds b.y s ∧ s.a.toNat ≤ b.a ∧
  (m 8).toNat ≤ b.saved ∧ (m 0x3ee).toNat ≤ 1

def next (b : Bounds) (o : Op) : Bounds :=
  let x := match o.x with
    | .hold => b.x
    | .slot => 1
    | .saved => b.saved
    | .five => 5
    | .any => 255
  let a := match o.a with
    | .slot => 1
    | .toggle => if b.a ≤ 1 then 1 else 255
    | .any => 255
  ⟨x,nextY b.y o.y o.taken,a,b.saved⟩

theorem next_sound (o : Op) (m : RAM) (s free : Reg)
    (guard : o.taken = true → s.zero = false)
    (h : Fits b m s) : Fits (next b o) m (advance o m s free) := by
  obtain ⟨hx,hy,ha,hs,hl⟩ := h
  refine ⟨?_,y_sound o m s free guard hy,?_,hs,hl⟩
  · cases eq : o.x <;> simp [next,advance,eq] <;> omega
  · have flip : ∀ a : Byte, a.toNat ≤ 1 → (a ^^^ 1).toNat ≤ 1 := by decide +kernel
    cases eq : o.a <;> simp only [next,advance,eq]
    all_goals first | omega | (split <;> first | omega | exact flip s.a (by omega))

def implies (b c : Bounds) : Bool :=
  b.x ≤ c.x && b.a ≤ c.a && b.saved ≤ c.saved &&
    (c.y == .any || b.y == c.y || (c.y == .small && b.y != .any))

theorem weaken (h : Fits b m s) (ok : implies b c = true) : Fits c m s := by
  simp only [implies,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true,
    beq_iff_eq,bne_iff_ne] at ok
  obtain ⟨⟨⟨x,a⟩,saved⟩,y⟩ := ok
  refine ⟨Nat.le_trans h.1 x,?_,Nat.le_trans h.2.2.1 a,Nat.le_trans h.2.2.2.1 saved,h.2.2.2.2⟩
  have k := h.2.1
  rcases y with (any|same)|⟨small,notAny⟩
  · rw [any]; trivial
  · rw [← same]; exact k
  · rw [small]
    cases eq : b.y <;> simp [eq,holds] at k notAny ⊢ <;> omega

end Speedrun.Selector.Index
