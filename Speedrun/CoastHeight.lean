import Speedrun.CoastCoin
import Speedrun.CoastCeiling
import Speedrun.CoastFloor
import Speedrun.CoastGravity
import Speedrun.CoastSide

namespace Speedrun.Warps.Skid
open Selector Offsets

structure HeightCode (rom : ROM) : Prop where
  gravity : GravityCode rom
  ceiling : CeilingCode rom
  floor : FloorCode rom
  coin : PickupCode rom

/-- Y after collision and the packed velocity of the next move. -/
def InPassage (y : Nat) (v : Int) (coin : Bool) :=
  73 ≤ y ∧ y ≤ 176 ∧ (y ≤ 77 → 0 ≤ v) ∧ (y = 176 → v ≤ 0) ∧ (160 ≤ y → coin = false)

/-- Distinguish Y before the foot probes from Y after any snap.
Only require the floor trace if the coin is already gone. Exclude
new launches after ceiling hits and downward motion from support. -/
structure HeightStep (rom : ROM) (pixel y z : Nat) (v w : Int) (coin next : Bool) : Prop where
  move : ∃ raw frac, HeightSpeed v frac ∧ VerticalMove rom y raw v frac ∧
    (z = raw ∨ (z = raw / 16 * 16 ∧ raw % 16 ≤ 4)) ∧
    (73 ≤ raw → raw ≤ 77 → ∃ b, CeilingContact rom pixel raw b ∧
      (b.msb = false → 0 ≤ w)) ∧
    CoinStep rom pixel raw coin next ∧
    (coin = false → 176 ≤ raw → raw ≤ 180 → 0 < v → FloorLanding rom pixel raw z)
  support : z = 176 → w ≤ 0

theorem HeightStep.preserve (code : HeightCode rom) (step : HeightStep rom pixel y z v w coin next)
    (lo : 464 ≤ pixel) (hi : pixel ≤ 471) (prev : InPassage y v coin) : InPassage z w next := by
  obtain ⟨low,high,up,down,clear⟩ := prev
  obtain ⟨⟨raw,frac,speed,motion,snap,head,pick,floor⟩,support⟩ := step
  obtain ⟨_,_,_,_⟩ := motion.bounds code.gravity low high speed
  have bounds : 73 ≤ raw ∧ raw ≤ 180 := by omega
  have landing : 176 < raw → z = 176 := by
    intro h
    exact (floor (clear (by omega)) (by omega) bounds.2 (by omega)).snap code.floor lo hi (by omega) bounds.2
  have gone : 160 ≤ z → next = false := by
    intro deep
    by_cases near : 160 ≤ y
    · exact pick.1 (clear near)
    exact pick.clear code.coin lo hi (by omega) (by omega)
  refine ⟨by omega,by omega,?_,support,gone⟩
  intro near
  obtain ⟨b,contact,next⟩ := head bounds.1 (by omega)
  exact next (contact.stopped code.ceiling lo hi bounds.1 (by omega))

/-- First three calls end at ticks 199, 200 and 201. During neutral
drift the probes see the position before the wall correction. -/
def probePosition (x : Nat → Int) (j : Nat) :=
  if j < 3 then x (199+j) else x (201+(j-3))

structure Passage (rom : ROM) (x : Nat → Int) (y : Nat → Nat) (w : Nat → Int) (coin : Nat → Bool) : Prop where
  entry : InPassage (y 0) (w 0) (coin 0)
  step : ∀ j < 8, ∃ pixel : Nat, (if j < 3 then
      (probePosition x j)/256 - 1 ≤ (pixel : Int) ∧ (pixel : Int) ≤ (probePosition x j)/256 + 1
    else (pixel : Int) = (probePosition x j)/256) ∧
    HeightStep rom pixel (y j) (y (j+1)) (w j) (w (j+1)) (coin j) (coin (j+1))

private theorem excursion (p : Nat → Int) (n : Nat) (early : n ≤ 4)
    (back : p n = p 0) (hit : p 0 / 256 = 469)
    (step : ∀ i < n, p (i+1) = p i ∨ p (i+1) = (p i-256)%16777216 ∨
      p (i+1) = (p i+256)%16777216) :
    ∀ j ≤ n, 467 ≤ p j / 256 ∧ p j / 256 ≤ 471 := by
  have out (i : Nat) (h : i ≤ n) :
      p 0 - 256*(i : Int) ≤ p i ∧ p i ≤ p 0 + 256*(i : Int) := by
    induction i with
    | zero => omega
    | succ i ih =>
      have := ih (by omega)
      have := step i h
      omega
  intro j hj
  have tail (i : Nat) (h : i ≤ n) (l : j ≤ i) :
      p j - 256*((i : Int)-j) ≤ p i ∧ p i ≤ p j + 256*((i : Int)-j) := by
    induction i with
    | zero => rw [show j = 0 by omega]; omega
    | succ i ih =>
      by_cases eq : j = i+1
      · rw [eq]
        omega
      have := ih (by omega) (by omega)
      have := out i (by omega)
      have := step i h
      omega
  have := tail n (Nat.le_refl n) hj
  have := out j hj
  omega

/-- The approach to any four-pixel loss can afford at most sixteen
subpixels of lost travel in total after tick 50. This fixes the
integer X coordinate on every approach frame. -/
theorem FourSlip.approach (schedule : FourSlip x a b)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (start : x 0 ≤ 40*256) (lo : 50 ≤ i) (order : i ≤ j) (hi : j ≤ a) :
    8176 ≤ lost x i ∧ lost x i ≤ lost x j ∧ lost x j ≤ 8192 ∧
    x i / 256 = 5*(i : Int)/2 - 32 ∧
    640*((j : Int)-i)-16 ≤ x j - x i := by
  have clock := schedule.clock
  have cap := candidate.2.2.2
  have cost := opening.cost
  have first := mono cap lo (by omega)
  have mid := mono cap order (by omega)
  have last := mono cap hi (by omega)
  have impact : x (a+1) - x a ≤ 384 := candidate.1.1
  have pixel := schedule.pixel
  have fraction := schedule.fraction
  have parity := schedule.parity
  unfold lost at *
  omega

theorem Passage.height (code : HeightCode rom) (trace : Passage rom x y w coin)
    (opening : Drop.Opening x s) (start : x 0 ≤ 40*256)
    (candidate : FourTwo.Contender x 200 b) (schedule : FourSlip x 200 b)
    (early : n ≤ 4) (back : x (201+n) = x 201)
    (step : ∀ i < n, x (201+i+1) = x (201+i) ∨ x (201+i+1) = (x (201+i)-256)%16777216 ∨
      x (201+i+1) = (x (201+i)+256)%16777216) : InPassage (y (4+n)) (w (4+n)) (coin (4+n)) := by
  have hit : x 201 / 256 = 469 := by simpa using schedule.pixel
  have path := excursion (fun i ↦ x (201+i)) n early back hit step
  have before : x 199 / 256 = 465 := (schedule.approach candidate opening start
    (by decide : 50 ≤ 199) (by decide : 199 ≤ 200) (by decide)).2.2.2.1
  have last : x 200 / 256 = 468 := (schedule.approach candidate opening start
    (by decide : 50 ≤ 200) (by decide : 200 ≤ 200) (by decide)).2.2.2.1
  have range (j : Nat) (h : j < 4+n) :
      ∃ pixel : Nat, 464 ≤ pixel ∧ pixel ≤ 471 ∧
        HeightStep rom pixel (y j) (y (j+1)) (w j) (w (j+1)) (coin j) (coin (j+1)) := by
    obtain ⟨p,link,move⟩ := trace.step j (by omega)
    refine ⟨p,?_,?_,move⟩
    all_goals
      unfold probePosition at link
      by_cases first : j < 3
      · have cases : j = 0 ∨ j = 1 ∨ j = 2 := by omega
        rcases cases with rfl|rfl|rfl <;> simp at link <;> omega
      · have := path (j-3) (by omega)
        simp [first] at link
        omega
  suffices ∀ i ≤ 4+n, InPassage (y i) (w i) (coin i) from this _ (Nat.le_refl _)
  intro i hi
  induction i with
  | zero => exact trace.entry
  | succ i ih =>
    obtain ⟨_,lo,hi,move⟩ := range i hi
    exact move.preserve code lo hi (ih (by omega))

/-- Exclude the four-pixel loss at tick 200 without assuming a
height interval at any of the five candidate drift contacts. -/
theorem excludeHeight200 (code : MotionCode rom) (wall : ImpedeBlock rom)
    (select : Selector.Selector rom) (side : SideCode rom) (direction : DirectionBlock rom)
    (heightCode : HeightCode rom) (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x 200 b) (opening : Drop.Opening x s)
    (r : Recovery.Trace x b 24 v f) (calls : TailCalls rom x b v f air)
    (brake : BrakeEvidence rom x n) (high : 1024 ≤ slip x 200 b)
    (u : Nat → Int) (saved : Nat → Byte) (fly : Nat → Bool) (raw : Nat → Byte)
    (initial : 0 ≤ u 0 ∧ u 0 ≤ 255) (eq : u 12 = v 0)
    (moves : ∀ i < 12, DriftMotion rom (u i) (u (i+1)) (saved i) (saved (i+1)) (fly i) (raw i))
    (pos : ∀ i < 12, DriftPosition rom (x (201+i)) (x (201+i+1)) (u i) (fly i) (raw i))
    (release : AirSelection rom (saved 12) (v 1))
    (trace : DirectionTrace rom x 200 d u fly raw) (path : Passage rom x y w coin)
    (contacts : ∀ i ≤ 4, x (201+i) = x 201 →
      (168 ≤ y (4+i) → coin (4+i) = false) →
      ContactAt rom (x (201+i)) (x (201+i+1)) (d (i+1)) (y (4+i))) : False := by
  have duration : b-200-1 ≤ 17 := candidate.1.2.2.2.1
  have finish : b ≤ 525 := by omega
  have endpt := roomForTail room opening (by omega : b ≤ 551) (.inl finish)
  obtain ⟨schedule,fast⟩ :=
    fourSlipForce code wall select room short endpt candidate opening r calls brake high
  refine excludeCoast469 code wall schedule (by decide) (by omega) fast u saved fly raw
    initial eq moves pos release side direction (candidate.2.2.1 s opening) d trace
    (by simpa using schedule.pixel) ?_
  intro i early back
  obtain ⟨_,_,_,_,_,_,_,_,_,link⟩ := fast
  obtain ⟨_,_,same,coast⟩ := link u saved fly raw initial eq moves release
  have valid := path.height heightCode opening room.start candidate schedule early back (by
    intro j hj
    obtain ⟨air,neutral,_⟩ := coast j (by omega)
    have call := pos j (by omega)
    rw [air,neutral,same j (by omega)] at call
    exact call.coast code wall initial.1 initial.2)
  exact ⟨_,Nat.le_trans (by decide : 72 ≤ 73) valid.1,
    Nat.le_trans valid.2.1 (by decide),contacts i early back (fun h ↦ valid.2.2.2.2 (by omega))⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.HeightStep.preserve
#print axioms Speedrun.Warps.Skid.excludeHeight200
#print axioms Speedrun.Warps.Skid.FourSlip.approach
