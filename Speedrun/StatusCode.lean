import Speedrun.Status

namespace Speedrun.Selector.Graphics.Status
open Background

def rule (p : Nat) : Rule :=
  match p with
  | 0x863f => .storeA
  | 0x8a4d => .fixedY
  | 0x8a4f | 0x8a51 | 0x8a54 | 0x8a56 | 0x8a58 | 0x8a8c | 0x8a97 => .draw
  | 0x8a88 => .loadY
  | 0x8a8b => .incY
  | 0x8a8f => .decY
  | 0x8a90 => .copyY
  | 0x8a91 => .clear
  | 0x8a92 => .addTen
  | 0x8a94 => .jumpA
  | 0x8a99 => .saveY
  | 0x8acb => .restoreY
  | 0x8ad0 | 0x8ad6 | 0x8adc | 0x8ae2 | 0x8ae7 | 0x8aed | 0x8af2
  | 0x8af5 | 0x8afa | 0x8afd | 0x8b02 => .paint
  | 0x8f16 => .cmp
  | 0x8f18 => .bcs
  | 0x8f1a => .pha
  | 0x8f1b => .asl
  | 0x8f1c => .tay
  | 0x8f1d => .loadX
  | 0x8f20 | 0x8f22 | 0x8f24 | 0x8f26 | 0x8f28 | 0x8f2b | 0x8f2e => .prefixXY
  | 0x8f31 => .lookup
  | 0x8f34 => .writeLength
  | 0x8f37 => .saveLength
  | 0x8f39 => .saveX
  | 0x8f3b | 0x8f3c | 0x8f3d | 0x8f40 | 0x8f41 | 0x8f44 => .scratch
  | 0x8f45 => .restore
  | 0x8f47 | 0x8f4a => .digit
  | 0x8f4d => .inx
  | 0x8f4e => .iny
  | 0x8f4f => .dec
  | 0x8f51 => .bne
  | 0x8f53 | 0x8f55 => .finish
  | 0x8f58 => .bump 6
  | 0x8f59 => .bump 7
  | 0x8f5a => .bump 8
  | 0x8f5b => .cursor
  | 0xbc39 => .loadY
  | 0xbc3c => .leading
  | 0xbc3f => .branch
  | 0xbc41 => .blank
  | 0xbc43 => .replaceZero
  | _ => if Index.between p 0x8a9b 0x8ac9 then .scratchY
         else if Index.between p 0x8acd 0x8b07 then .draw else .skip

def shape (r : ROM) (p : Nat) : Bool :=
  let op := r p
  let arg := r (p+1)
  let addr := arg + 256 * r (p+2)
  match rule p with
  | .skip => true
  | .fixedY => op == 0xa0 && arg == 65
  | .incY => op == 0xc8
  | .draw => [0xa9,0xae,0xd0,0x20,0x86,0xbd,0xa5,0x18,0x69,0xa6,0x60].contains op
  | .paint => op == 0x99
  | .saveY => op == 0x84 && arg == 1
  | .scratchY => [0x0a,0xaa,0xa0,0xa5,0xc9,0x90,0x29,0xa9,0x18,0x69,0x65].contains op ||
    ([0x84,0x85,0x26].contains op && arg != 1)
  | .restoreY => op == 0xa4 && arg == 1
  | .decY => op == 0x88
  | .copyY => op == 0x98
  | .clear => op == 0x18
  | .addTen => op == 0x69 && arg == 10
  | .jumpA => op == 0x4c
  | .storeA => op == 0x8d && addr == 0x300
  | .loadY => op == 0xac && addr == 0x300
  | .leading => op == 0xb9 && addr == 0x2fb
  | .branch => op == 0xd0 && arg != 0
  | .blank => op == 0xa9
  | .replaceZero => op == 0x99 && addr == 0x2fb
  | .cmp => op == 0xc9 && arg == 6
  | .bcs => op == 0xb0 && arg != 0
  | .pha => op == 0x48
  | .asl => op == 0x0a
  | .tay => op == 0xa8
  | .loadX => op == 0xae && addr == 0x300
  | .prefixXY => [0xa9,0xc0,0xd0,0x9d,0xb9].contains op
  | .lookup => op == 0xb9 && addr == 0x8ef5
  | .writeLength => op == 0x9d
  | .saveLength => op == 0x85 && arg == 3
  | .saveX => op == 0x86 && arg == 2
  | .scratch => [0x68,0xaa,0xbd,0x38,0xf9,0xa8].contains op
  | .restore => op == 0xa6 && arg == 2
  | .digit => op == 0xb9 || op == 0x9d
  | .inx | .bump _ => op == 0xe8
  | .iny => op == 0xc8
  | .dec => op == 0xc6 && arg == 3
  | .bne => op == 0xd0 && arg != 0
  | .finish => op == 0xa9 || op == 0x9d
  | .cursor => op == 0x8e && addr == 0x300

def tag (p : Nat) := (tags false (rule p)).1

def step (r : ROM) : Score.Step := fun p q m s n t =>
  Effect r (q != p+2) m s n t (rule p)

def permitted (p : Nat) (fixed : Bool) :=
  -- $DE1C ends in a tail jump to the same fixed-offset renderer.
  let caller := Index.between p 0x8a4d 0x8a60 || Index.between p 0xde1c 0xde22
  if fixed then caller || Index.between p 0x8a97 0x8b07 else !caller

def modes (test : Bool → Bool) := test false && test true

theorem modeAt (ok : modes test = true) (fixed : Bool) : test fixed = true := by
  simp [modes] at ok
  cases fixed
  · exact ok.1
  · exact ok.2

def control (p q : Nat) (fixed : Bool) :=
  !permitted p fixed || (permitted q fixed &&
    (rule p != .fixedY || fixed) && (rule p != .decY || !fixed))

def link (p q : Nat) :=
  tags (q != p+2) (rule p) == (tag p,tag q)

theorem next (enabled : control p q fixed = true) (perm : permitted p fixed = true)
    (room : used m ≤ 140) (tab : table r = true) (ok : link p q = true) (h : holds fixed (tag p) m s)
    (stable : rule p ≠ .skip → rule p ≠ .cursor → rule p ≠ .storeA → n 0x300 = m 0x300)
    (eff : step r p q m s n t) : holds fixed (tag q) n t := by
  have eq := beq_iff_eq.mp ok
  simp [control,perm] at enabled
  have result := sound room tab (fixed := fixed) (op := rule p) (taken := q != p+2) (m := m) (s := s)
    (n := n) (t := t) (by grind) (by grind) (by rw [eq]; exact h) stable eff
  rw [eq] at result
  exact result

inductive Kind where
  | other | data | scratch | cursor | blank | paint | storeA

def kind : Rule → Kind
  | .skip => .other
  | .paint => .paint
  | .storeA => .storeA
  | .cursor => .cursor
  | .replaceZero => .blank
  | .prefixXY | .writeLength | .digit | .finish => .data
  | _ => .scratch

def validStore (r : ROM) (p a : Nat) : Bool :=
  match kind (rule p) with
  | .other =>
    match Score.mode r p with
    | .graphics _ => false
    | d => a + Score.largest d < 0x300 || 0x300 < a
  | .paint => r p == 0x99 && 0x300 ≤ a &&
    match Score.mode r p with
    | .graphics hi => hi == 141
    | _ => false
  | .storeA => p == 0x863f && a == 0x300 &&
    match Score.mode r p with
    | .direct => true
    | _ => false
  | .blank => p == 0xbc43 && a == 0x2fb && r p == 0x99 &&
    match Score.mode r p with
    | .graphics hi => hi == 156
    | _ => false
  | .data => r p == 0x9d && 0x300 < a &&
    match Score.mode r p with
    | .graphics hi => hi == 147
    | _ => false
  | .scratch => a < 0x300 &&
    match Score.mode r p with
    | .direct => true
    | _ => false
  | .cursor => p == 0x8f5b && a == 0x300 &&
    match Score.mode r p with
    | .direct => true
    | _ => false

theorem dataBound (k : kind op = .data) (h : holds fixed (tags false op).1 m s) :
    s.x.toNat ≤ used m + 6 := by
  cases op <;> simp [kind,tags,holds,used] at k h ⊢ <;> omega

theorem paintBound (k : kind op = .paint) (h : holds fixed (tags false op).1 m s) :
    1 ≤ s.y.toNat ∧ s.y.toNat ≤ used m + 1 := by
  cases op <;> simp [kind] at k
  cases fixed <;> simp [holds,tags,used] at h ⊢ <;> omega

/-- The drawing subroutine returns its restored Y to the caller. -/
def post (p : Nat) : Tag := if Index.between p 0x8a97 0x8b07 then .draw else .none

def accepts (need haveTag : Tag) := need == .none || need == haveTag

theorem accept (ok : accepts need haveTag = true) (h : holds fixed haveTag m s) :
    holds fixed need m s := by
  simp [accepts] at ok
  rcases ok with rfl|rfl <;> first | exact h | trivial

/-- Only the coin eraser starts a fixed-offset draw. Its caller
requires no register postcondition. -/
def callMode (a : Nat) (fixed : Bool) := fixed || a == 0x8a4d || a == 0xde1c

def enter (p a q : Nat) (fixed : Bool) :=
  !permitted p fixed ||
    (permitted a (callMode a fixed) &&
      (callMode a fixed == fixed || (tag a == .none && tag q == .none)))

end Speedrun.Selector.Graphics.Status
