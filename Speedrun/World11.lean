import Std

namespace Speedrun.World11

/-- Small Mario's two foot probes in the pipe-entry collision check.
Positions are in the search model's units of 1/256 pixel. -/
def atBonusPipe (x : Nat) : Prop :=
  (x + 0x300) / 0x1000 = 57 ∧ (x + 0xc00) / 0x1000 = 58

/-- The horizontal window alone is necessary for pipe entry. The collision
routine also checks vertical position, tile types and player state. -/
theorem atBonusPipe_iff (x : Nat) :
    atBonusPipe x ↔ 0x39400 ≤ x ∧ x < 0x39d00 := by
  unfold atBonusPipe
  omega

end Speedrun.World11

#print axioms Speedrun.World11.atBonusPipe_iff
