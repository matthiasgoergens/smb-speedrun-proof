import Speedrun.RapidWindow

namespace Speedrun.Warps.Skid.FallWitness
open Selector

/- A synthetic sequence of gravity calls. Add four rows to the
starting height to place all probes inside the visible playfield. -/
def y (i : Nat) : Int :=
  4*4096 + [2544,4095,5758,7565,9484,11547,13722,16041,18472,19496][i]?.getD 0

def v (i : Nat) : Int :=
  [1551,1663,1807,1919,2063,2175,2319,2431,1024,1120][i]?.getD 0

def g (i : Nat) : Nat :=
  [112,144,112,144,112,144,112,96,96][i]?.getD 0

private def state (i : Nat) : CPU :=
  let m : RAM := fun a => match a with
    | 0xce => BitVec.ofInt 8 (y i / 256)
    | 0x416 => BitVec.ofInt 8 (y i)
    | 0x9f => BitVec.ofInt 8 (v i / 256)
    | 0x433 => BitVec.ofInt 8 (v i)
    | 0x709 => BitVec.ofNat 8 (g i)
    | _ => 0
  ⟨m,0,0,false,false,false⟩

/-- Independent dry rates and an initial speed cap alone allow ten
probes in the band. This supplies no launch or horizontal path. -/
theorem counterexample (code : PlayerGravity rom) :
    v 0 ≤ 1551 ∧ ¬ FallRange (v 0) (g 0) ∧
    (∀ i : Fin 10, 0 ≤ v i ∧ y i < 207*256 ∧ 1280 ≤ y i%4096) ∧
    (∀ i : Fin 9, (g i = 96 ∨ g i = 112 ∨ g i = 144) ∧
      Integrate rom (y i) (v i) (y (i.val+1)) (v (i.val+1)) (g i)) := by
  refine ⟨by decide +kernel,by unfold FallRange; decide +kernel,by decide +kernel,?_⟩
  intro i
  refine ⟨?_,state i,?_,?_,?_,?_⟩
  all_goals try rw [code]
  all_goals revert i; decide +kernel

#print axioms counterexample
end Speedrun.Warps.Skid.FallWitness
