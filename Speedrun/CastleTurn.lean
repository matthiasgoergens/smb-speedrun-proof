import Speedrun.CastleRuns

namespace Speedrun.Warps.CastleRuns

/-- Braking into an airborne reversal. Index j counts backwards
from the last nonnegative velocity. Allow walking friction for the
last 15 updates, a change of facing, then full running friction. -/
def braking (r : Int) (i : Nat) : Int :=
  let j := 24-(i : Int)
  (if j ≤ 14 then r+416*j else r+416*13+456*(j-14))/256

/-- Accelerating back towards the pipe. Allow 416 for the first
15 moves, 456 thereafter, with at least 380 lost by move 17. -/
def back (r : Int) (i : Nat) : Int :=
  let j := (i : Int)+1
  0 - ((r-416*min j 15-456*max 0 (j-15)+(if 17 ≤ j then 380 else 0))/256)

/-- A grounded skid can erase a positive speed below byte 11.
Count backwards from the update before the skid. -/
def skid (i : Nat) : Int :=
  let j := 16-(i : Int)
  (2815+416*min j 9+456*max 0 (j-9))/256

def fromRest (i : Nat) : Int :=
  let j := (i : Int)+1
  if j ≤ 17 then min 24 (-((208-416*j)/256))
  else -((-6144-456*(j-17)+(if 19 ≤ j then 228 else 0))/256)

/-- a is time up to the start of braking and b is time after
the first 27 return ticks. Give away full left speed for b. -/
def Air (lo hi : Int) (n : Nat) :=
  ∃ a b d e f, Run a d ∧ Stretch 25 (braking hi) e ∧
    329*256 ≤ d+e ∧ Stretch 27 (back lo) f ∧
    52*256 < f + 640*(b : Int) ∧ a+25+27+b ≤ n

def Ground (n : Nat) :=
  ∃ a b d e f, Run a d ∧ Stretch 17 skid e ∧
    328*256 ≤ d+e ∧ Stretch 27 fromRest f ∧
    51*256 < f + 640*(b : Int) ∧ a+17+6+27+b ≤ n

/-- Split the residual speed into two bins. Within each bin give
the runner the best possible speed in each direction. -/
def Turn (n : Nat) := Air 0 255 n ∨ Air 256 415 n ∨ Ground n

theorem turn_lower (h : Turn n) : 195 ≤ n := by
  rcases h with ⟨a,b,d,e,f,r,w,x,z,pipe,time⟩ |
    ⟨a,b,d,e,f,r,w,x,z,pipe,time⟩ | ⟨a,b,d,e,f,r,w,x,z,pipe,time⟩
  · have := run_bound r
    rw [stretch_iff,show span 25 (braking 255) = 7856 by decide] at w
    rw [stretch_iff,show span 27 (back 0) = 9840 by decide] at z
    omega
  · have := run_bound r
    rw [stretch_iff,show span 25 (braking 415) = 8112 by decide] at w
    rw [stretch_iff,show span 27 (back 256) = 9456 by decide] at z
    omega
  · have := run_bound r
    rw [stretch_iff,show span 17 skid = 6448 by decide] at w
    rw [stretch_iff,show span 27 fromRest = 9152 by decide] at z
    omega

theorem turn_ref : Turn 195 :=
  .inl ⟨137,6,76368,7856,9840,run_ok (by decide) (by decide) (by decide),
    stretch_iff.mpr (by decide),by decide,stretch_iff.mpr (by decide),
    by decide,by decide⟩

/-- If braking can use the high bin while the return uses the low
one, the projection admits a one-tick saving. No inputs are implied. -/
theorem uncoupled : Air 0 415 194 ∧ ¬ Turn 194 := by
  refine ⟨⟨136,6,76304,8112,9840,run_ok (by decide) (by decide) (by decide),
    stretch_iff.mpr (by decide),by decide,stretch_iff.mpr (by decide),
    by decide,by decide⟩,?_⟩
  intro h
  have := turn_lower h
  omega

end Speedrun.Warps.CastleRuns
#print axioms Speedrun.Warps.CastleRuns.uncoupled
#print axioms Speedrun.Warps.CastleRuns.turn_lower
#print axioms Speedrun.Warps.CastleRuns.turn_ref
