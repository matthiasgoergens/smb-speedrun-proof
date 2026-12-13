import Std

namespace Speedrun.ColumnCPU

/-- A cell contains the byte plus one. Zero means that no value has
been supplied yet. Reads of such cells stop the calculation. -/
def cell (m addr : Nat) := (m >>> (9*addr)) % 512

def put (m addr value : Nat) :=
  m - (cell m addr <<< (9*addr)) + ((value+1) <<< (9*addr))

def seed (pairs : List (Nat × Nat)) :=
  pairs.foldl (fun m p => put m p.1 p.2) 0

abbrev Program := Nat → Nat

/-- Project the NES CPU to the registers and flags used by area
drawing. The stack is local to the call. Ordinary memory accesses
to the stack page and accesses to devices are rejected. -/
structure State where
  pc : Nat
  ram : Nat
  a : Nat := 0
  x : Nat := 0
  y : Nat := 0
  z : Bool := false
  n : Bool := false
  c : Bool := false
  stack : List Nat := []

namespace State

def flags (s : State) (v : Nat) := {s with z := v == 0, n := v ≥ 128}
def lda (s : State) (v : Nat) := {s.flags v with a := v}
def ldx (s : State) (v : Nat) := {s.flags v with x := v}
def ldy (s : State) (v : Nat) := {s.flags v with y := v}

def cmp (s : State) (a b : Nat) :=
  {s.flags ((a+256-b)%256) with c := a ≥ b}

def add (s : State) (b : Nat) :=
  let v := s.a + b + s.c.toNat
  {s.lda (v%256) with c := v ≥ 256}

def jump (s : State) (pc : Nat) := {s with pc}
def skip (s : State) (k : Nat) := s.jump (s.pc+k)
def branch (s : State) (offset : Nat) (take : Bool) :=
  if take then s.jump ((s.pc+2+offset+(if offset < 128 then 0 else 65280))%65536)
  else s.skip 2

def operand (op : Nat) :=
  match op with
  | 0x10 | 0x30 | 0x90 | 0xb0 | 0xd0 | 0xf0
  | 0xa9 | 0xa2 | 0xa0 | 0xc9 | 0xc0 | 0xe0 | 0x29 | 0x69 | 0xe9 => 1
  | 0xa4 | 0xa5 | 0xa6 | 0x84 | 0x85 | 0x86 | 0x24 | 0x65 => 2
  | 0xb5 | 0x95 => 3
  | 0xb1 | 0x91 => 4
  | 0xac | 0xad | 0xae | 0x8c | 0x8d | 0xcd | 0x6d | 0x0d | 0xee | 0x20 | 0x4c | 0x6c => 5
  | 0xbd | 0xbc | 0x9d | 0xde => 6
  | 0xb9 | 0xd9 | 0x79 => 7
  | _ => 0

def localAddr (p : Nat) := p < 256 || (512 ≤ p && p < 2048)

def read (s : State) (rom : Program) (addr : Nat) : Option Nat := do
  if addr ≥ 0x8000 then
    let b := rom addr
    guard (b < 256)
    return b
  guard (localAddr addr)
  let v := cell s.ram addr
  guard (0 < v && v ≤ 256)
  return v-1

def write (s : State) (addr v : Nat) : Option State := do
  guard (localAddr addr)
  return {s with ram := put s.ram addr v}

def step (s : State) (rom : Program) : Option State := do
  let op := rom s.pc
  let mode := operand op
  let b := rom (s.pc+1)
  let h := rom (s.pc+2)
  guard (mode == 0 || b < 256)
  guard (mode < 5 || h < 256)
  let t := s.skip (if mode == 0 then 1 else if mode < 5 then 2 else 3)
  let p := b + 256*h
  let addr ← match mode with
    | 3 => pure ((b+s.x)%256)
    | 4 => do
      let lo ← s.read rom b
      let hi ← s.read rom ((b+1)%256)
      pure ((lo+256*hi+s.y)%65536)
    | 5 => pure p
    | 6 => pure ((p+s.x)%65536)
    | 7 => pure ((p+s.y)%65536)
    | _ => pure b
  match op with
  | 0x10 => return s.branch b (!s.n)
  | 0x30 => return s.branch b s.n
  | 0x90 => return s.branch b (!s.c)
  | 0xb0 => return s.branch b s.c
  | 0xd0 => return s.branch b (!s.z)
  | 0xf0 => return s.branch b s.z
  | 0x18 => return {t with c := false}
  | 0x38 => return {t with c := true}
  | 0x4c => return s.jump p
  | 0x6c =>
    let lo ← s.read rom p
    let hi ← s.read rom (256*(p/256)+(p+1)%256)
    return s.jump (lo+256*hi)
  | 0x20 =>
    let ret := s.pc+2
    return {s.jump p with stack := ret%256 :: ret/256 :: s.stack}
  | 0x60 =>
    let lo::hi::rest := s.stack | none
    return {s.jump (lo+256*hi+1) with stack := rest}
  | 0x48 => return {t with stack := s.a :: s.stack}
  | 0x68 =>
    let v::rest := s.stack | none
    return {t.lda v with stack := rest}
  | 0x0a | 0x2a =>
    let v := 2*s.a + (if op == 0x2a then s.c.toNat else 0)
    return {t.lda (v%256) with c := v ≥ 256}
  | 0x4a => return {t.lda (s.a/2) with c := s.a%2 == 1}
  | 0x98 => return t.lda s.y
  | 0xa8 => return t.ldy s.a
  | 0xe8 => return t.ldx ((s.x+1)%256)
  | 0xc8 => return t.ldy ((s.y+1)%256)
  | 0xca => return t.ldx ((s.x+255)%256)
  | 0x88 => return t.ldy ((s.y+255)%256)
  | 0x84 | 0x8c => t.write addr s.y
  | 0x86 => t.write addr s.x
  | 0x85 | 0x8d | 0x91 | 0x95 | 0x9d => t.write addr s.a
  | _ =>
    let v ← if mode == 1 then pure b else s.read rom addr
    match op with
    | 0xa9 | 0xa5 | 0xb5 | 0xad | 0xbd | 0xb9 | 0xb1 => return t.lda v
    | 0xa4 | 0xa0 | 0xac | 0xbc => return t.ldy v
    | 0xa6 | 0xa2 | 0xae => return t.ldx v
    | 0xc9 | 0xcd | 0xd9 => return t.cmp s.a v
    | 0xc0 => return t.cmp s.y v
    | 0xe0 => return t.cmp s.x v
    | 0x24 => return {t with z := (s.a &&& v) == 0, n := v ≥ 128}
    | 0x29 => return t.lda (s.a &&& v)
    | 0x0d => return t.lda (s.a ||| v)
    | 0x65 | 0x69 | 0x6d | 0x79 => return t.add v
    | 0xe9 => return t.add (255-v)
    | 0xee | 0xde =>
      let w := (v + (if op == 0xee then 1 else 255))%256
      (t.flags w).write addr w
    | _ => none

def run (rom : Program) : Nat → State → Option State
  | 0, _ => none
  | fuel+1, s =>
    if rom s.pc == 0x60 && s.stack.isEmpty then some s
    else match step s rom with
      | some t => run rom fuel t
      | none => none

end State
end Speedrun.ColumnCPU
