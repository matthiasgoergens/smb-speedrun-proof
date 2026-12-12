import Speedrun.Bonus
import Speedrun.Friction
import Speedrun.OpeningJump
import Speedrun.Runs

namespace Speedrun.World11.Bonus

open NES

structure Air where
  x : Int
  velocity : Velocity
  absolute : Nat

def Air.low (s : Air) : Prop :=
  s.absolute < 25 ∧ -24 ≤ signedByte s.velocity.speed ∧ signedByte s.velocity.speed ≤ 24

/-- Airborne X_Physics selects running speed from the saved magnitude.
If neither direction is pressed, LRAir skips friction and the magnitude
can stay stale. Allow both choices of friction index and facing. -/
def Air.step (s t : Air) : Prop :=
  ∃ w : Velocity,
    ((w = s.velocity ∧ t.absolute = s.absolute) ∨
      (∃ fast turn mask,
        w = s.velocity.friction
          (physics false (if 25 ≤ s.absolute then .run else .walk) fast false turn) mask ∧
        t.absolute = (signedByte w.speed).natAbs)) ∧
    (t.velocity = w ∨ t.velocity.speed = 0) ∧
    (t.x - s.x ≤ max 256 (16 * signedByte w.speed))

private theorem walking_cap (v : Velocity) (fast turn : Bool) (mask : Fin 4)
    (lo : -24 ≤ signedByte v.speed) (hi : signedByte v.speed ≤ 24) :
    let d := signedByte (v.friction (physics false .walk fast false turn) mask).speed;
    -24 ≤ d ∧ d ≤ 24 := by
  have spec : let p := physics false .walk fast false turn
              signedByte p.left = -24 ∧ signedByte p.right = 24 ∧ p.adder < 1024 := by
    cases fast <;> cases turn <;> decide
  generalize physics false .walk fast false turn = p at *
  obtain ⟨l,r,a⟩ := spec
  have bound (add : Bool) :
      -24 ≤ signedByte (v.adjust p add).speed ∧ signedByte (v.adjust p add).speed ≤ 24 := by
    have eq := (v.adjust_exact p add (by omega) (by omega) (by omega) a).1
    unfold Velocity.units at eq
    split at eq <;> omega
  unfold Velocity.friction
  repeat' split
  all_goals first | exact ⟨lo,hi⟩ | exact bound _

theorem Air.advance (low : s.low) (step : Air.step s t) :
    t.low ∧ t.x ≤ s.x + 384 := by
  obtain ⟨w, update, reset, pos⟩ := step
  obtain ⟨recorded, lo, hi⟩ := low
  have cap : t.absolute < 25 ∧ -24 ≤ signedByte w.speed ∧ signedByte w.speed ≤ 24 := by
    rcases update with ⟨rfl, stale⟩ | ⟨fast, turn, mask, rfl, fresh⟩
    · exact ⟨stale ▸ recorded, lo, hi⟩
    simp only [ite_eq_right (Nat.not_le.mpr recorded)] at *
    have h := walking_cap s.velocity fast turn mask lo hi
    exact ⟨by omega, h⟩
  refine ⟨⟨cap.1, ?_⟩, by omega⟩
  rcases reset with same | zero
  · rw [same]; exact cap.2
  · rw [zero]; decide

theorem Air.distance (run : Runs Air.step n start finish) (low : start.low) :
    finish.low ∧ finish.x ≤ start.x + 384 * (n : Int) := by
  induction run with
  | zero => exact ⟨low, by simp⟩
  | tick _ step ih =>
    obtain ⟨prev, pos⟩ := ih low
    obtain ⟨next, dx⟩ := advance prev step
    exact ⟨next, by omega⟩

/-- A slow or medium jump beginning after the wall. Charge full running
speed before launch and after landing. Only the low jump is discounted. -/
def LowJump (ticks : Nat) : Prop :=
  ∃ (side before n later : Nat) (start finish : Air) (c : Jump.Class) (y v : Nat → Int),
    45 ≤ side ∧ start.x < 51 * 256 + 640 * (before : Int) ∧
    start.low ∧ Runs Air.step n start finish ∧
    y 0 = 0 ∧ v 0 = Jump.launch c ∧ 0 < n ∧ 0 ≤ y n ∧
    (∀ k < n, y (k+1) ≤ y k + v k ∧ v (k+1) ≤ v k + Jump.gravity c k) ∧
    195 * 256 ≤ finish.x + 640 * (later : Int) ∧ side + before + n + later ≤ ticks

theorem low_time (jump : LowJump ticks) : 112 ≤ ticks := by
  obtain ⟨side,before,n,later,start,finish,c,y,v,wall,pos,low,run,
    init,speed,positive,floor,air,pipe,elapsed⟩ := jump
  have duration := Jump.landing c y v n init speed air positive floor
  have dx := (Air.distance run low).2
  omega

/-- The first unsupported ground update has no vertical motion. Permit
any retained subpixel and the strongest ordinary fall acceleration. -/
def WalkOff (ticks : Nat) : Prop :=
  ∃ (edge n : Nat) (y v : Nat → Int),
    Platform edge ∧ y 0 < 256 ∧ v 0 ≤ 0 ∧
    (∀ k < n, y (k+1) ≤ y k + v k ∧ v (k+1) ≤ v k + 144) ∧
    48 * 256 ≤ y n ∧ edge + n ≤ ticks

private def dropBound : Nat → Int
  | 0 => 255
  | k+1 => dropBound k + 144 * (k : Int)

theorem walk_time (walk : WalkOff ticks) : 113 ≤ ticks := by
  obtain ⟨edge,n,y,v,platform,init,speed,air,floor,elapsed⟩ := walk
  have early := platform_time platform
  have bound : y n ≤ dropBound n ∧ v n ≤ 144 * (n : Int) := by
    clear floor elapsed
    induction n with
    | zero => rw [dropBound]; omega
    | succ k ih =>
      have prev := ih fun i hi => air i (by omega)
      have step := air k (by omega)
      rw [dropBound]
      omega
  by_cases short : n < 14
  · have below : (List.range 14).all (fun i => decide (dropBound i < 48*256)) = true := by
      decide
    have := of_decide_eq_true (List.all_eq_true.mp below n (List.mem_range.mpr short))
    omega
  · omega

inductive Exit (ticks : Nat) : Prop where
  | fast (flight : Room ticks)
  | low (jump : LowJump ticks)
  | walk (drop : WalkOff ticks)

theorem exit_time (exit : Exit ticks) : 111 ≤ ticks := by
  cases exit with
  | fast flight => exact room_time flight
  | low jump => have := low_time jump; omega
  | walk drop => have := walk_time drop; omega

end Speedrun.World11.Bonus

#print axioms Speedrun.World11.Bonus.low_time
#print axioms Speedrun.World11.Bonus.exit_time
