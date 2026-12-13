import Speedrun.TurnBack
import Speedrun.FastTail
import Speedrun.DriftForce

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- The room-length guard follows from either the release clock
or the remaining distance to the pipe. -/
theorem roomForTail (room : FreezeSearch.Room x n count) (opening : Drop.Opening x s)
    (finish : b ≤ 551) (early : b ≤ 525 ∨ x b ≤ 1273*256) : b+24 ≤ n-6 := by
  have start := room.start
  have pre := opening.cost
  have size := room.room
  have travel := mono room.cap (by omega : 50 ≤ n-6) (by omega)
  have brake := charge room.brake
  rw [show deficit stop 6 = 1936 by decide,show n-6+6=n by omega] at brake
  have pipe := room.pipe
  unfold lost at *
  have remaining := mono room.cap (by omega : b ≤ n) (Nat.le_refl n)
  unfold lost at remaining
  omega

/-- Impact pixel, impact fraction and interval for a drift that
loses at least four pixels. The position is measured after impact. -/
structure FourSlip (x : Nat → Int) (a b : Nat) : Prop where
  clock : b = a+13
  parity : a % 2 = 0
  pixel : x (a+1)/256 = 5*((a : Int)/2)-31
  fraction : 128 ≤ x (a+1)%256 ∧ x (a+1)%256 ≤ 144
  gain : 2032 ≤ x b - x (a+1) ∧ x b - x (a+1) ≤ 2048
  cost : 14064 ≤ lost x b ∧ lost x b ≤ 14080

theorem wallSchedule (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (deadline : lost x b ≤ 14080) :
    8 ≤ b-a-1 ∧ b-a-1 ≤ 14 ∧ slip x a b ≤ 1040 ∧
      (1024 ≤ slip x a b → FourSlip x a b) := by
  have pre := candidate.2.2.1 s opening
  obtain ⟨hit,pushes,duration,_,_,_,rise,_,v,f,r,_⟩ := candidate.1
  have lead := (pairedRecovery r).1
  unfold lost at *
  unfold slip
  have near (h : 1024 ≤ 256*((b : Int)-a-1) - (x b - x (a+1))) :
      b = a+13 := by omega
  refine ⟨duration,by omega,?_,?_⟩
  · by_cases high : 1024 ≤ 256*((b : Int)-a-1) - (x b - x (a+1))
    · have := near high
      omega
    omega
  intro high
  have clock := near high
  have narrow : 640*(a : Int)-7808 ≤ x (a+1) ∧ x (a+1) ≤ 640*(a : Int)-7792 := by omega
  have even : a % 2 = 0 := by omega
  constructor
  · exact clock
  · exact even
  · omega
  · omega
  · omega
  · unfold lost
    omega

def HighRecovery (rom : ROM) (v : Nat → Int) (f : Nat → Nat) (air : Nat → Bool) :=
  704 ≤ v 1 ∧ 248 ≤ v 0 ∧ (∀ i, 1 ≤ i → i ≤ 14 → f i ≠ 1) ∧
    6552 ≤ v 15 ∧ f 15 = 1 ∧ 6400 ≤ v 16 ∧ f 16 ≠ 1 ∧ air 14 = false ∧ air 15 = false ∧
    (∀ (u : Nat → Int) (saved : Nat → Byte) (fly : Nat → Bool) (raw : Nat → Byte),
      0 ≤ u 0 ∧ u 0 ≤ 255 → u 12 = v 0 →
      (∀ i < 12, DriftMotion rom (u i) (u (i+1)) (saved i) (saved (i+1)) (fly i) (raw i)) →
      AirSelection rom (saved 12) (v 1) →
      248 ≤ u 0 ∧ 25 ≤ saved 0 ∧ (∀ i ≤ 12, u i = u 0) ∧
        (∀ i < 12, fly i = true ∧ raw i = 0 ∧ saved i = saved 12))

/-- Apply the geometric filter and exact speed thresholds together.
The drift calls, when supplied, must all coast at the impact force. -/
theorem fourSlipForce (code : MotionCode rom) (wall : ImpedeBlock rom)
    (select : Selector.Selector rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (endpt : b+24 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (r : Recovery.Trace x b 24 v f) (calls : TailCalls rom x b v f air)
    (brake : BrakeEvidence rom x n) (high : 1024 ≤ slip x a b) :
    FourSlip x a b ∧ HighRecovery rom v f air := by
  have post := (budget24 code room short endpt).2 brake
  have recovery := (tailPrice code r calls).1
  have schedule := (wallSchedule candidate opening (by omega)).2.2.2 high
  have cheap : lost x (b+24) ≤ lost x b + 7536 := by have := schedule.cost; omega
  obtain ⟨first,force,away⟩ := fastForce code r calls cheap
  obtain ⟨speed,right,next,back,_⟩ := fastTurn code r calls cheap
  have ground : air 14 = false := by
    have step : v 15 ≤ max (v 14) 0 + 456 := (r.step 14 (by decide)).gain
    have cap : v 14 ≤ 6159 := (r.early (i := 14) (by decide) (by decide)).1
    have h := ((calls 14 (by decide) (by decide)).walkCap code (by omega)).2 (by omega)
    cases e : air 14 with
    | false => rfl
    | true =>
      have : v 15 ≤ 6399 := h (.inr e)
      omega
  have turn := (calls 15 (by decide) (by decide)).groundedTurn code right back
  refine ⟨schedule,first,force,away,speed,right,next,back,ground,turn,?_⟩
  intro u saved fly raw start eq moves release
  obtain ⟨same,coast⟩ := driftForce code wall select u saved fly raw (n := 12)
    (by decide) start moves release (by omega)
  have := same 12 (by decide)
  refine ⟨by omega,?_,same,coast⟩
  rw [(coast 0 (by decide)).2.2]
  exact release.high code select (by omega)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.wallSchedule
#print axioms Speedrun.Warps.Skid.fourSlipForce
