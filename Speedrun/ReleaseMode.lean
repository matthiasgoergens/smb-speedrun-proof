import Speedrun.FootEntry

namespace Speedrun.Warps.Skid
open Selector

/-- Background collision entry, after the engine-mode guards.
Both grounded and climbing states become falling on dry land. -/
def modeEntry (rom : ROM) (s : CPU) (test : Byte → Bool) :=
  run rom (.before 0xdc86) (fun m ↦ test (m 0x1d)) 12 0xdc73 s

def ModeCode (rom : ROM) :=
  ∀ s test, modeEntry rom s test =
    choose (inv (equal (s.ram 0x704) 0)) (test 1)
      (choose (equal (s.ram 0x1d) 0) (test 2)
        (choose (inv (equal (s.ram 0x1d) 3)) (test (s.ram 0x1d)) (test 2)))

theorem modeEntry.moving (code : ModeCode rom)
    (seen : modeEntry rom s (fun state ↦ state == mode) = true) : mode ≠ 0 := by
  rw [code] at seen
  intro zero
  subst mode
  simp [choose,inv,equal] at seen
  exact seen.2.1 seen.2.2.2

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.modeEntry.moving
