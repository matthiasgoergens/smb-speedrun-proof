import Speedrun.QueueReset

namespace Speedrun.Selector.AreaCycle

/-- Two ways to leave the scroll gate. The parser call resets the
secondary cursor on a new column, but leaves $071F and $0773 intact. -/
def gate (r : ROM) (s : CPU) (test : Bool → Byte → Byte → Bool) :=
  run r .rts (fun m => test false (m 0x71f) (m 0x773)) 18 0xaf6f s ||
  run r (.call 0xaf8f 0x92b0) (fun m => test true (m 0x71f) (m 0x773)) 18 0xaf6f s

def branches (s : CPU) (skip parse : Bool) :=
  choose (equal (s.ram 0x773) 6) skip
    (choose (inv (equal (s.ram 0x71f) 0)) parse
      (choose ((s.ram 0x73d - 32).msb) skip parse))

def task (b : Byte) : Byte := if b = 0 then 8 else b
def index (b : Byte) := BitVec.ofNat 8 (b.toNat + 255)

/-- JSR at $92C8 pushes $92CA. JumpEngine reads the table just
after this return address. Check JMP ($0006) separately. -/
def dispatch (r : ROM) (s : CPU) (test : Nat → Bool) :=
  execute r (.call 0x92c8 0x8e04) (fun t =>
    execute r (.before 0x8e16) (fun u =>
      test ((u.ram 6).toNat + 256 * (u.ram 7).toNat))
      16 0x8e04 t 0 [0xca,0x92]) 1 0x92c8 s 0 []

def prepare (r : ROM) (s : CPU) (test : Byte → Byte → Byte → Bool) :=
  execute r (.call 0x92bc 0x92c8) (fun u =>
    test u.a (u.ram 0x71f) (u.ram 0x773)) 8 0x92b0 s 0 []

def finish (r : ROM) (s : CPU) (test : Bool → Byte → Byte → Bool) :=
  run r .rts (fun m => test false (m 0x71f) (m 0x773)) 4 0x92bf s ||
  run r (.call 0x92c4 0x896a) (fun m => test true (m 0x71f) (m 0x773)) 4 0x92bf s

def column (r : ROM) (s : CPU) (test : Byte → Byte → Bool) :=
  run r .rts (fun m => test (m 0x71f) (m 0x773)) 12 0x92db s

def target (i : Nat) := match i % 4 with
  | 0 => 0x92db
  | 1 | 2 => 0x88ae
  | _ => 0x93fc

structure Code (r : ROM) : Prop where
  gateCode : ∀ s test, gate r s test =
    let b := s.ram 0x71f
    let c := s.ram 0x773
    branches s (test false b c) false || branches s false (test true b c)
  prepareCode : ∀ s test, prepare r s test =
    let b := s.ram 0x71f
    let c := s.ram 0x773
    choose (inv (equal b 0)) (test (index b) b c) (test 7 8 c)
  indirect : r 0x8e16 = 0x6c ∧ r 0x8e17 = 6 ∧ r 0x8e18 = 0
  jumpCode : ∀ (s : CPU) test (i : Fin 8),
    dispatch r {s with a := BitVec.ofNat 8 i.val} test = test (target i.val)
  columnCode : ∀ s test, column r s test =
    let b := test (s.ram 0x71f) (s.ram 0x773)
    choose (inv (equal (mask (BitVec.ofNat 8 ((s.ram 0x726).toNat + 1)) 15) 0)) b b
  finishCode : ∀ s test, finish r s test =
    let b := s.ram 0x71f - 1
    let c := s.ram 0x773
    choose (inv (equal b 0)) (test false b c) false ||
    choose (inv (equal b 0)) false (test true b c)

end Speedrun.Selector.AreaCycle
