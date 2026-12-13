import Std

namespace Speedrun.Selector

abbrev Byte := BitVec 8
abbrev RAM := Nat → Byte
abbrev ROM := Nat → Nat

structure CPU where
  ram : RAM
  a : Byte
  y : Byte
  zero : Bool
  carry : Bool
  negative : Bool

-- Keep symbolic tests intact while reducing instruction fetch and RAM.
@[irreducible] def choose (b t f : Bool) := if b then t else f
@[irreducible] def equal (a b : Byte) := a == b
@[irreducible] def ge (a b : Byte) := decide (a ≥ b)
@[irreducible] def inv (a : Bool) := !a
@[irreducible] def mask (a b : Byte) := a &&& b

def CPU.store (s : CPU) (addr : Nat) (v : Byte) : CPU :=
  {s with ram := fun i => if i = addr then v else s.ram i}

def CPU.lda (s : CPU) (v : Byte) : CPU :=
  {s with a := v, zero := equal v 0, negative := v.msb}

def CPU.ldy (s : CPU) (v : Byte) : CPU :=
  {s with y := v, zero := equal v 0, negative := v.msb}

def CPU.cmp (s : CPU) (v : Byte) : CPU :=
  {s with zero := equal s.a v, carry := ge s.a v, negative := (s.a - v).msb}

/-- Binary addition on the NES. SBC adds the complemented operand and
the carry from the previous byte. Carry set means no borrow. -/
def arithmetic (a b : Byte) (add carry : Bool) : Byte × Bool :=
  let rhs := if add then b.toNat else 255 - b.toNat
  let sum := a.toNat + rhs + carry.toNat
  (BitVec.ofNat 8 sum, decide (256 ≤ sum))

def CPU.calculate (s : CPU) (b : Byte) (add : Bool) : CPU :=
  let (v,c) := arithmetic s.a b add s.carry
  {s.lda v with carry := c}

inductive Exit where
  | rts
  | rtsX (expected : Byte)
  | call (pc target : Nat)
  | before (pc : Nat)
  deriving DecidableEq

/-- Discharge the page check even when Y is symbolic. -/
def indexedROM (addr : Nat) (y : Byte) :=
  if 0x8000 ≤ addr ∧ addr ≤ 0xff00 then true else decide ((addr+y.toNat)%65536 ≥ 0x8000)

theorem indexedROM_exact (addr : Nat) (y : Byte) :
    indexedROM addr y = true ↔ (addr+y.toNat)%65536 ≥ 0x8000 := by
  unfold indexedROM
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
    simp only [true_iff]
    omega
  simp

/-- Stop at a specific PC, RTS or call site. For JSR also require the
expected destination. Unknown opcodes and exhaustion fail. -/
def execute (rom : ROM) (exit : Exit) (post : CPU → Bool) :
    Nat → Nat → CPU → Byte → List Byte → Bool
  | 0, _, _, _, _ => false
  | fuel+1, pc, s, x, stack =>
    if exit = .before pc then post s else
    let arg := rom (pc+1)
    let addr := arg + 256 * rom (pc+2)
    let imm := BitVec.ofNat 8 arg
    let resume := execute rom exit post fuel
    let next := fun addr t => resume addr t x stack
    let branch := fun (take : Bool) =>
      let target := if arg < 128 then pc+2+arg else pc+2+arg-256
      choose take (next target s) (next (pc+2) s)
    match rom pc with
    | 0x60 =>
      -- Indexed callers can require that the callee returns a known X.
      if exit = .rts then post s else if exit = .rtsX x then post s else false
    | 0x20 => if exit = .call pc addr then post s else false
    | 0x10 => branch (inv s.negative)
    | 0x30 => branch s.negative
    | 0x18 => next (pc+1) {s with carry := false}
    | 0x38 => next (pc+1) {s with carry := true}
    | 0x69 => next (pc+2) (s.calculate imm true)
    | 0x7d =>
      let effective := (addr + x.toNat) % 65536
      if effective ≥ 0x8000 then
        next (pc+3) (s.calculate (BitVec.ofNat 8 (rom effective)) true)
      else if effective < 0x800 then next (pc+3) (s.calculate (s.ram effective) true)
      else false
    | 0x79 | 0xf9 =>
      let effective := (addr + s.y.toNat) % 65536
      if indexedROM addr s.y then
        next (pc+3) (s.calculate (BitVec.ofNat 8 (rom effective)) (rom pc == 0x79))
      else false
    | 0xe9 => next (pc+2) (s.calculate imm false)
    | 0xe5 => next (pc+2) (s.calculate (s.ram arg) false)
    | 0x6d => next (pc+3) (s.calculate (s.ram addr) true)
    | 0xed => next (pc+3) (s.calculate (s.ram addr) false)
    | 0x45 => next (pc+2) (s.lda (s.a ^^^ s.ram arg))
    | 0x7e =>
      let effective := (addr + x.toNat) % 65536
      if effective < 0x800 then
        let old := s.ram effective
        let v := BitVec.ofNat 8 (old.toNat / 2 + 128 * s.carry.toNat)
        next (pc+3) {(s.store effective v) with zero := equal v 0, negative := v.msb, carry := old.getLsbD 0}
      else false
    | 0x49 => next (pc+2) (s.lda (s.a ^^^ imm))
    | 0x4a => next (pc+1) {s.lda (s.a >>> 1) with carry := s.a.getLsbD 0}
    | 0xaa => resume (pc+1) {s with zero := equal s.a 0, negative := s.a.msb} s.a stack
    | 0xa8 => next (pc+1) (s.ldy s.a)
    | 0x98 => next (pc+1) (s.lda s.y)
    | 0x8a => next (pc+1) (s.lda x)
    | 0xa2 => resume (pc+2) {s with zero := equal imm 0, negative := imm.msb} imm stack
    | 0xa6 =>
      let v := s.ram arg
      resume (pc+2) {s with zero := equal v 0, negative := v.msb} v stack
    | 0xae =>
      if addr < 0x800 then
        let v := s.ram addr
        resume (pc+3) {s with zero := equal v 0, negative := v.msb} v stack
      else false
    | 0xbe =>
      let effective := (addr + s.y.toNat) % 65536
      if effective ≥ 0x8000 then
        let v := BitVec.ofNat 8 (rom effective)
        resume (pc+3) {s with zero := equal v 0, negative := v.msb} v stack
      else false
    | 0xe0 =>
      next (pc+2) {s with zero := equal x imm, carry := ge x imm, negative := (x - imm).msb}
    | 0xe4 =>
      let v := s.ram arg
      next (pc+2) {s with zero := equal x v, carry := ge x v, negative := (x - v).msb}
    | 0xca =>
      let v := x - 1
      resume (pc+1) {s with zero := equal v 0, negative := v.msb} v stack
    | 0xe8 =>
      let v := x + 1
      resume (pc+1) {s with zero := equal v 0, negative := v.msb} v stack
    | 0xc0 =>
      next (pc+2) {s with zero := equal s.y imm, carry := ge s.y imm, negative := (s.y - imm).msb}
    | 0xb5 => next (pc+2) (s.lda (s.ram ((arg + x.toNat) % 256)))
    | 0xbd =>
      let effective := (addr + x.toNat) % 65536
      -- A base up to $0700 stays in RAM even with an arbitrary byte X.
      if addr ≤ 0x700 then next (pc+3) (s.lda (s.ram effective))
      else if 0x8000 ≤ addr ∧ addr ≤ 0xff00 then
        next (pc+3) (s.lda (BitVec.ofNat 8 (rom (addr + x.toNat))))
      else if effective ≥ 0x8000 then next (pc+3) (s.lda (BitVec.ofNat 8 (rom effective)))
      else if effective < 0x800 then next (pc+3) (s.lda (s.ram effective))
      else false
    | 0x95 => next (pc+2) (s.store ((arg + x.toNat) % 256) s.a)
    | 0x99 => next (pc+3) (s.store ((addr + s.y.toNat) % 65536) s.a)
    | 0x9d => next (pc+3) (s.store ((addr + x.toNat) % 65536) s.a)
    | 0x09 => next (pc+2) (s.lda (s.a ||| imm))
    | 0x0d =>
      if addr < 0x800 then next (pc+3) (s.lda (s.a ||| s.ram addr))
      else false
    | 0x05 => next (pc+2) (s.lda (s.a ||| s.ram arg))
    | 0xd5 => next (pc+2) (s.cmp (s.ram ((arg + x.toNat) % 256)))
    | 0xf5 => next (pc+2) (s.calculate (s.ram ((arg + x.toNat) % 256)) false)
    | 0x75 => next (pc+2) (s.calculate (s.ram ((arg + x.toNat) % 256)) true)
    | 0x65 => next (pc+2) (s.calculate (s.ram arg) true)
    | 0x2a =>
      let v := BitVec.ofNat 8 (2 * s.a.toNat + s.carry.toNat)
      next (pc+1) {s.lda v with carry := s.a.msb}
    | 0x6a =>
      let v := BitVec.ofNat 8 (s.a.toNat / 2 + 128 * s.carry.toNat)
      next (pc+1) {s.lda v with carry := s.a.getLsbD 0}
    | 0x48 => resume (pc+1) s x (s.a :: stack)
    | 0x68 => match stack with
      | [] => false
      | value :: tail => resume (pc+1) (s.lda value) x tail
    | 0x0a => {(s.lda (s.a <<< 1)) with carry := s.a.msb} |> next (pc+1)
    | 0xbc =>
      if 0x8000 ≤ addr ∧ addr ≤ 0xff00 then
        next (pc+3) (s.ldy (BitVec.ofNat 8 (rom (addr + x.toNat))))
      else if addr + x.toNat < 0x800 then next (pc+3) (s.ldy (s.ram (addr + x.toNat)))
      else false
    | 0xac => next (pc+3) (s.ldy (s.ram addr))
    | 0xa0 => next (pc+2) (s.ldy imm)
    | 0xa4 => next (pc+2) (s.ldy (s.ram arg))
    | 0x84 => next (pc+2) (s.store arg s.y)
    | 0x8e => if addr < 0x800 then next (pc+3) (s.store addr x) else false
    | 0x86 => next (pc+2) (s.store arg x)
    | 0xc8 => next (pc+1) (s.ldy (BitVec.ofNat 8 (s.y.toNat + 1)))
    | 0x88 => next (pc+1) (s.ldy (BitVec.ofNat 8 (s.y.toNat + 255)))
    | 0xa9 => next (pc+2) (s.lda imm)
    | 0xa5 => next (pc+2) (s.lda (s.ram arg))
    | 0xad => next (pc+3) (s.lda (s.ram addr))
    | 0xb9 | 0xd9 =>
      let effective := (addr + s.y.toNat) % 65536
      let read := fun v => next (pc+3) (if rom pc = 0xb9 then s.lda v else s.cmp v)
      if 0x8000 ≤ addr ∧ addr ≤ 0xff00 then read (BitVec.ofNat 8 (rom (addr + s.y.toNat)))
      else if effective ≥ 0x8000 then read (BitVec.ofNat 8 (rom effective))
      else if effective < 0x800 then read (s.ram effective)
      else false
    | 0xdd | 0x1d =>
      let effective := (addr + x.toNat) % 65536
      let read := fun v => next (pc+3) (if rom pc = 0xdd then s.cmp v else s.lda (s.a ||| v))
      if effective ≥ 0x8000 then read (BitVec.ofNat 8 (rom effective))
      else if effective < 0x800 then read (s.ram effective)
      else false
    | 0xc6 =>
      let dest := arg
      let v := s.ram dest - 1
      next (pc+2) {(s.store dest v) with zero := equal v 0, negative := v.msb}
    | 0xb4 => next (pc+2) (s.ldy (s.ram ((arg + x.toNat) % 256)))
    | 0xb1 =>
      let ptr := (s.ram arg).toNat + 256 * (s.ram ((arg+1)%256)).toNat
      let effective := (ptr + s.y.toNat) % 65536
      if effective ≥ 0x8000 then
        next (pc+2) (s.lda (BitVec.ofNat 8 (rom effective)))
      else if effective < 0x800 then next (pc+2) (s.lda (s.ram effective))
      else false
    | 0x91 =>
      let ptr := (s.ram arg).toNat + 256 * (s.ram ((arg+1)%256)).toNat
      let effective := (ptr + s.y.toNat) % 65536
      if effective < 0x800 then next (pc+2) (s.store effective s.a) else false
    | 0x85 => next (pc+2) (s.store arg s.a)
    | 0x8d => next (pc+3) (s.store addr s.a)
    | 0x8c => next (pc+3) (s.store addr s.y)
    | 0x25 => next (pc+2) (s.lda (mask s.a (s.ram arg)))
    | 0x2c =>
      if addr < 0x800 then
        let v := s.ram addr
        next (pc+3) {s with zero := equal (mask s.a v) 0, negative := v.msb}
      else false
    | 0x2d => next (pc+3) (s.lda (mask s.a (s.ram addr)))
    | 0x29 => next (pc+2) (s.lda (mask s.a imm))
    | 0xc5 => next (pc+2) (s.cmp (s.ram arg))
    | 0xcd => next (pc+3) (s.cmp (s.ram addr))
    | 0xc9 => next (pc+2) (s.cmp imm)
    | 0xee =>
      if addr < 0x800 then
        let v := BitVec.ofNat 8 ((s.ram addr).toNat + 1)
        next (pc+3) {s.store addr v with zero := equal v 0, negative := v.msb}
      else false
    | 0xde =>
      let effective := (addr + x.toNat) % 65536
      if effective < 0x800 then
        let v := s.ram effective - 1
        next (pc+3) {(s.store effective v) with zero := equal v 0, negative := v.msb}
      else false
    | 0xce =>
      if addr < 0x800 then
        let v := s.ram addr - 1
        next (pc+3) {s.store addr v with zero := equal v 0, negative := v.msb}
      else false
    | 0xe6 =>
      let v := BitVec.ofNat 8 ((s.ram arg).toNat + 1)
      next (pc+2) {s.store arg v with zero := equal v 0, negative := v.msb}
    | 0x0e =>
      let v := BitVec.ofNat 8 (2 * (s.ram addr).toNat)
      next (pc+3) {s.store addr v with zero := equal v 0, negative := v.msb, carry := decide (128 ≤ (s.ram addr).toNat)}
    | 0x2e =>
      let v := BitVec.ofNat 8 (2 * (s.ram addr).toNat + (if s.carry then 1 else 0))
      next (pc+3) {s.store addr v with zero := equal v 0, negative := v.msb, carry := decide (128 ≤ (s.ram addr).toNat)}
    | 0x4c => next addr s
    | 0x90 => branch (inv s.carry)
    | 0xb0 => branch s.carry
    | 0xd0 => branch (inv s.zero)
    | 0xf0 => branch s.zero
    | _ => false

/-- The selector routines never read X or touch the data stack.
The player movement wrapper uses execute directly with arbitrary X. -/
def run (rom : ROM) (exit : Exit) (post : RAM → Bool) (fuel pc : Nat) (s : CPU) :=
  execute rom exit (fun t => post t.ram) fuel pc s 0 []

def check (rom : ROM) := run rom .rts

end Speedrun.Selector
