import Speedrun.WholeRun

namespace Speedrun.Warps.Vine

/-- The phase is the low pair of bits of the next frame counter
seen by the vine handler. A pause may freeze both counters. -/
structure Plant where
  phase : Fin 4
  height : Nat

def Step (a b : Plant) :=
  a = b ∨ (b.phase.val = (a.phase.val+1)%4 ∧
    b.height ≤ a.height + (if 2 ≤ a.phase.val then 1 else 0))

/-- Credit for an initial pair of growth ticks. -/
def credit (p : Plant) := min p.phase.val (4-p.phase.val)

theorem growth (run : Runs Step n a b) :
    2*b.height + credit b ≤ 2*a.height + credit a + n := by
  induction run with
  | zero => omega
  | tick _ h ih =>
    rcases h with rfl | ⟨phase,limit⟩
    · omega
    unfold credit at *
    split at limit <;> omega

def Grow (height ticks : Nat) :=
  ∃ a b, a.height ≤ 1 ∧ Runs Step ticks a b ∧ height ≤ b.height

theorem delay (g : Grow h n) : 2*h ≤ n+4 := by
  obtain ⟨a,b,start,run,finish⟩ := g
  have := growth run
  unfold credit at *
  omega

/-- Both timers start with one free pixel. On the second vine
grant one pixel of initial vertical fraction. Even upward motion
at 224 subpixels per tick needs 100 ticks to cover 87 pixels. -/
def Route (ticks : Nat) :=
  ∃ hit first second climb out back head start peak pipe,
    Travel 640 (head-40) hit ∧ 1024 ≤ head+8 ∧
    Grow 32 first ∧ Grow 96 second ∧ Travel 224 (240-152-1) climb ∧
    start ≤ 80 ∧ 957 ≤ peak ∧ pipe < 813 ∧
    Travel 640 (peak-start) out ∧ Travel 640 (peak-pipe) back ∧
    hit+first+second+climb+out+back ≤ ticks

theorem lower (route : Route ticks) : 1148 ≤ ticks := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,approach,_,a,b,climb,_,_,_,out,back,_⟩ := route
  have := travel_bound approach
  have := delay a
  have := delay b
  have := travel_bound climb
  have := travel_bound out
  have := travel_bound back
  omega

/-- The shared split record counts 75 transfer ticks separately.
Refund all of them before comparing with the down-pipe route. -/
theorem later (route : Route (ticks+75))
    (card : Card 19 4 (542 + ticks + 48 + 27 + 48) elapsed) : 1912 ≤ elapsed := by
  have := lower route
  obtain ⟨_,grid,lo,hi⟩ := card
  omega

end Speedrun.Warps.Vine
#print axioms Speedrun.Warps.Vine.lower
#print axioms Speedrun.Warps.Vine.later
