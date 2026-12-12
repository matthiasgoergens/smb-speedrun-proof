import Speedrun.WholeRun
import Speedrun.Transfer
import Speedrun.Offsets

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

namespace Direct
open World11.Transfer

/-- An entrance through the ordinary underground fall, followed by
net displacement at the cap. The head probe adds eight pixels. -/
def Approach (ticks : Nat) :=
  ∃ x : Nat → Int, x 0 ≤ 40*256 ∧ Offsets.Window x 0 50 Offsets.drop ∧
    50 ≤ ticks ∧ x ticks ≤ x 50 + 640*((ticks : Int)-50) ∧
    1024*256 ≤ x ticks + 8*256

theorem hit (a : Approach ticks) : 418 ≤ ticks := by
  obtain ⟨x,start,openFall,_,cap,head⟩ := a
  have h := Offsets.charge openFall
  rw [show Offsets.deficit Offsets.drop 50 = 17632 by decide, Nat.zero_add] at h
  unfold Offsets.lost at h
  omega

/-- The vine starts at Y = 80 and writes at tip + 16. Auto-climb
uses the lower side probe at Y + 24. An earlier write higher up
can reduce the climb distance but requires a taller vine. -/
def Catch (ticks : Nat) :=
  ∃ h y first up, Grow h first ∧ h ≤ 96 ∧ 8 ≤ y ∧ y < 32 ∧
    (96-h)/16 = (y+24)/16 ∧ Travel 224 (y+28) up ∧ first+up ≤ ticks

theorem catch_time (c : Catch ticks) : 122 ≤ ticks := by
  obtain ⟨h,y,_,_,g,_,_,_,row,climb,_⟩ := c
  have := delay g
  have := travel_bound climb
  by_cases high : y < 24 <;> omega

/-- Use only the common loading tasks before player spawn. -/
theorem setup (spawn : after .down k = Area.spawn) : 24 ≤ k := by
  have early : ∀ i : Fin 24, after .down i.val ≠ Area.spawn := by decide +kernel
  by_cases h : k < 24
  · exact False.elim (early ⟨k,h⟩ spawn)
  omega

/-- Permit entry from either side with no roof crossing or reversal.
The only post-release charge is net movement towards the first pipe. -/
def Path (ticks : Nat) :=
  ∃ approach grab load second climb run start pipe,
    Approach approach ∧ Catch grab ∧ after .down load = Area.spawn ∧
    Grow 96 second ∧ Travel 224 87 climb ∧
    start ≤ 80 ∧ 804 ≤ pipe ∧ Travel 640 (pipe-start) run ∧
    approach+grab+load+second+climb+run ≤ ticks

theorem lower (p : Path ticks) : 1142 ≤ ticks := by
  obtain ⟨_,_,_,_,_,_,_,_,a,b,c,d,e,_,_,r,_⟩ := p
  have := hit a
  have := catch_time b
  have := setup c
  have := delay d
  have := travel_bound e
  have := travel_bound r
  omega

end Direct
end Speedrun.Warps.Vine
#print axioms Speedrun.Warps.Vine.Direct.lower
#print axioms Speedrun.Warps.Vine.lower
#print axioms Speedrun.Warps.Vine.later
