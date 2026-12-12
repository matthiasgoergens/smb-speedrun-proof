import Speedrun.RunPost

namespace Speedrun.Selector.Head

def destinations := [0xbdd2,0xbb38,0xbdd8,0xbddf,0xbdd5]

def allowed : Option Nat → Bool
  | none => true
  | some pc => destinations.contains pc

/-- The BumpBlock dispatch pushes $BDBF, the address of the last
operand byte of JSR. JumpEngine consumes that return address as data. -/
def target (rom : ROM) (s : CPU) (x : Byte) (test : Option Nat → Bool) : Bool :=
  execute rom (.before 0x8e16) (fun t =>
    let dest := (t.ram 6).toNat + 256 * (t.ram 7).toNat
    test (some dest))
    16 0x8e04 s x [0xbf,0xbd]

def afterMatch (rom : ROM) (x : Byte) (test : Option Nat → Bool) (s : CPU) :=
  if s.carry then
    execute rom (.call 0xbdbd 0x8e04) (fun t => t.a.toNat < 9 && target rom t x test)
      8 0xbdb4 s x []
  else execute rom (.before 0xbde7) (fun _ => test none) 3 0xbdb4 s x []

def dispatch (rom : ROM) (s : CPU) (x : Byte) (test : Option Nat → Bool) :=
  execute rom (.call 0xbdb1 0xbdf6)
    (fun u => execute rom .rts (afterMatch rom x test) 62 0xbdf6 u x [])
    1 0xbdb1 s x []

/-- The exit instructions are checked separately. The only indirect
jump is JMP ($0006), with both bytes in zero page. -/
def SafeDispatch (rom : ROM) : Prop :=
  rom 0xbde7 = 0x60 ∧ rom 0x8e16 = 0x6c ∧ rom 0x8e17 = 6 ∧ rom 0x8e18 = 0 ∧
    ∀ s x, dispatch rom s x allowed = true

def Arrives (rom : ROM) (pc : Nat) :=
  ∃ s x, ∀ test, dispatch rom s x test = test (some pc)

theorem destination {rom : ROM} (safe : SafeDispatch rom) (run : Arrives rom pc) :
    pc ∈ destinations := by
  obtain ⟨s,x,eq⟩ := run
  exact List.contains_iff_mem.mp ((eq allowed).symm.trans (safe.2.2.2.2 s x))

def matched (s : CPU) := if s.y.toNat < 14 then true else !s.carry

theorem compose {rom : ROM}
    (entry : ∀ s x post, execute rom (.call 0xbdb1 0xbdf6) post 1 0xbdb1 s x [] = post s)
    (lookup : ∀ s x, execute rom .rts matched 62 0xbdf6 s x [] = true)
    (jump : ∀ s x, matched s = true → afterMatch rom x allowed s = true)
    (s : CPU) (x : Byte) : dispatch rom s x allowed = true := by
  unfold dispatch
  rw [entry]
  exact execute_mono rom .rts matched (afterMatch rom x allowed) (fun t => jump t x)
    _ _ _ _ _ (lookup s x)

end Speedrun.Selector.Head
