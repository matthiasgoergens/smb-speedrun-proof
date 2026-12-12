import Speedrun.Continue

namespace Speedrun.Warps.Retry
open Speedrun.Selector

/-- One-based world and level, with the halfway page for each level
in the direct route. -/
inductive Mark : Nat → Nat → Nat → Prop where
  | one : Mark 1 1 5
  | tunnel : Mark 1 2 6
  | four : Mark 4 1 6
  | roof : Mark 4 2 6
  | eight : Mark 8 1 0
  | bullet : Mark 8 2 0
  | hammer : Mark 8 3 0
  | castle : Mark 8 4 0

def select (rom : ROM) (w l : Nat) (camera : Byte) (s : CPU) (test : Byte → Bool) :=
  run rom (.call 0x9212 0x9282) (fun m => test (m 0x75b)) 24 0x91e9
    (((s.store 0x75f (BitVec.ofNat 8 (w-1))).store 0x75c
      (BitVec.ofNat 8 (l-1))).store 0x71a camera)

def Code (rom : ROM) :=
  ∀ {w l p}, Mark w l p → ∀ camera s test, select rom w l camera s test =
    test (if p ≤ camera.toNat then BitVec.ofNat 8 p else 0)

end Speedrun.Warps.Retry
