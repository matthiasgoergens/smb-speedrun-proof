import Speedrun.Selector

namespace Speedrun.Selector.QueueReset

/-- Immediately after UpdateScreen returns, up to the PPU register load. -/
def segment (r : ROM) (s : CPU) (x : Byte) (test : RAM → Bool) :=
  execute r (.before 0x80de) (fun t => test t.ram) 11 0x80c6 s x []

def clear (s : CPU) (base : Nat) :=
  (((s.store base 0).store (base+1) 0).store 0x773 0).ram

def Code (r : ROM) : Prop :=
  ∀ s x test, segment r s x test =
    choose (inv (equal (s.ram 0x773) 6)) (test (clear s 0x300)) (test (clear s 0x340))

theorem reset (code : Code r) (s : CPU) (x : Byte) (test : RAM → Bool) :
    segment r s x test =
      test (clear s (if s.ram 0x773 = 6 then 0x340 else 0x300)) := by
  rw [code]
  simp [choose,inv,equal]
  split <;> rfl

theorem cursor (code : Code r) (s : CPU) (x : Byte) (test : Byte → Byte → Byte → Bool) :
    segment r s x (fun m => test (m 0x300) (m 0x340) (m 0x773)) =
      if s.ram 0x773 = 6 then test (s.ram 0x300) 0 0 else test 0 (s.ram 0x340) 0 := by
  rw [reset code]
  split <;> rfl

end Speedrun.Selector.QueueReset

#print axioms Speedrun.Selector.QueueReset.cursor
