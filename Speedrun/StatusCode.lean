import Speedrun.Status

namespace Speedrun.Selector.Graphics.Status
open Background

def rule (p : Nat) : Rule :=
  match p with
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
  | _ => .skip

def shape (r : ROM) (p : Nat) : Bool :=
  let op := r p
  let arg := r (p+1)
  let addr := arg + 256 * r (p+2)
  match rule p with
  | .skip => true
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

def link (p q : Nat) :=
  tags (q != p+2) (rule p) == (tag p,tag q)

theorem next (tab : table r = true) (ok : link p q = true) (h : holds (tag p) m s)
    (stable : rule p ≠ .skip → rule p ≠ .cursor → n 0x300 = m 0x300)
    (eff : step r p q m s n t) : holds (tag q) n t := by
  have eq := beq_iff_eq.mp ok
  have result := sound tab (op := rule p) (taken := q != p+2) (m := m) (s := s)
    (n := n) (t := t) (by rw [eq]; exact h) stable eff
  rw [eq] at result
  exact result

inductive Kind where
  | other | data | scratch | cursor | blank

def kind : Rule → Kind
  | .skip => .other
  | .cursor => .cursor
  | .replaceZero => .blank
  | .prefixXY | .writeLength | .digit | .finish => .data
  | _ => .scratch

def validStore (r : ROM) (p a : Nat) : Bool :=
  match kind (rule p) with
  | .other =>
    match Score.mode r p with
    | .graphics hi => hi == 141
    | _ => true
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

theorem dataBound (k : kind op = .data) (h : holds (tags false op).1 m s) :
    s.x.toNat ≤ used m + 6 := by
  cases op <;> simp [kind,tags,holds] at k h <;> omega

end Speedrun.Selector.Graphics.Status
