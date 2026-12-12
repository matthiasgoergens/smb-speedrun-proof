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

namespace Speedrun.World11

/-- With the interval clock enabled and the music wait already satisfied,
the area load occurs on the tick after the six-count timer expires. -/
def loadAfterFlagArm (arm phase : Nat) : Nat :=
  arm + phase + 107

/-- QuickNES replay convention. The observed World 1-1 exit grid has
(arm + phase) mod 21 = 8. To beat the reference transition on frame 1942,
the timer must be armed on frame 1814 or earlier. -/
theorem beats_reference_load_iff (arm phase : Nat) (valid : phase ≤ 20)
    (grid : (arm + phase) % 21 = 8) :
    loadAfterFlagArm arm phase < 1942 ↔ arm ≤ 1814 := by
  unfold loadAfterFlagArm
  omega

-- The two observed arm events reach the same load frame.
example : loadAfterFlagArm 1815 20 = 1942 := by decide
example : loadAfterFlagArm 1819 16 = 1942 := by decide

end Speedrun.World11

#print axioms Speedrun.World11.beats_reference_load_iff

namespace Speedrun.World11

/-- FCEUmm PAL replay convention. The European Rev A interval clock reloads
to 17. An earlier World 1-2 load on the observed grid requires arm ≤ 1486. -/
theorem beats_pal_reference_load_iff (arm phase : Nat) (valid : phase ≤ 17)
    (grid : (arm + phase) % 18 = 10) :
    arm + phase + 92 < 1596 ↔ arm ≤ 1486 := by
  omega

end Speedrun.World11

#print axioms Speedrun.World11.beats_pal_reference_load_iff

namespace Speedrun.World11

/-- A coarse surface-route lower bound in NTSC replay coordinates. Each tick
can cover at most 640 subpixels, the pole costs at least the remaining
timer in score ticks, and raising the star flag costs at least 32 ticks.
No castle-walk time is charged. -/
theorem surface_arm_lower_bound (pole arm : Nat) (started : 194 ≤ pole)
    (travel : (3158 - 40) * 256 ≤ (pole - 194) * 640)
    (countdown : pole + (400 - (pole - 194 + 1) / 24) + 32 ≤ arm) :
    1822 ≤ arm := by
  omega

end Speedrun.World11

#print axioms Speedrun.World11.surface_arm_lower_bound
