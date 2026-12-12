import Speedrun.Scroll
import Speedrun.AccelModel

namespace Speedrun.Warps.Scroll
open World11.Accel NES

/-- ScrollHandler with zero platform displacement. The signed
displacement here is within three pixels, so DEY/BMI tests dx ≤ 0.
The saved screen position and either scroll inhibit may vary freely. -/
def amount (dx screen : Int) (locked collision : Bool) : Int :=
  if locked || collision || screen < 80 || dx ≤ 0 then 0
  else if screen < 112 ∧ 2 ≤ dx then dx-1 else dx

theorem amount_cap : amount dx screen lock timer ≤ max 0 dx := by
  unfold amount
  simp only [Bool.or_eq_true,decide_eq_true_eq]
  split <;> first | omega | split <;> omega

theorem movement (s : Frame) (i : Input) (ready : s.Ready) :
    let z := s.next i
    (-640 ≤ z.x-s.x ∧ z.x-s.x ≤ 640) ∧
    (0 ≤ s.velocity.units → -32 ≤ z.x-s.x) ∧
    (z.x < s.x ↔ z.velocity.units < 0) := by
  have dx : (s.next i).x = s.x + 16*((s.next i).velocity.units / 256) := rfl
  have bounded := (s.ready_next i ready).1
  simp [Velocity.bounded,speedLimit] at bounded
  have cap : -10240 ≤ (s.next i).velocity.units ∧ (s.next i).velocity.units ≤ 10495 := by
    unfold Velocity.units
    omega
  have rule := s.rule i 22 ready (by omega)
  have a := rule.adder
  have lim : ((physics false (s.mode i) s.fast false s.turn).adder : Int) ≤ 456 := by
    repeat' split at a
    all_goals omega
  have reset := rule.reset
  have friction := rule.friction
  simp only [Frame.project] at reset friction
  dsimp only
  rcases friction with change | coast
  · have := change.loss
    omega
  · omega

structure Control where
  input : Input
  screen : Int
  locked : Bool
  collision : Bool

/-- The left coordinate is unwrapped. No platform, side push or
off-screen correction during this stretch. -/
def run : List Control → Frame → Int → Frame × Int
  | [], s, left => (s,left)
  | i :: is, s, left =>
    let z := s.next i.input
    run is z (left + amount (z.x/256 - s.x/256) i.screen i.locked i.collision)

theorem projects (xs : List Control) (s : Frame) (left : Int) (ready : s.Ready)
    (h : Travel n x l s.x (s.x/256-left) (decide (s.velocity.units < 0))) :
    let (z,edge) := run xs s left
    Travel (n+xs.length) x l z.x (z.x/256-edge) (decide (z.velocity.units < 0)) := by
  induction xs generalizing n s left with
  | nil => exact h
  | cons i is ih =>
    simp only [run,List.length_cons,show n+(is.length+1) = n+1+is.length by omega]
    apply ih _ _ (s.ready_next i.input ready)
    obtain ⟨speed,reverse,sign⟩ := movement s i.input ready
    simp only [← sign]
    refine .move h speed (by simp; omega) ?_
    have := amount_cap (dx := (s.next i.input).x/256 - s.x/256)
      (screen := i.screen) (lock := i.locked) (timer := i.collision)
    omega

theorem approach (xs : List Control) (s : Frame) (left : Int) (ready : s.Ready)
    (forward : 0 ≤ s.velocity.units) (p : Freeze.Prefix t s.x (s.x/256-left)) :
    let (z,edge) := run xs s left
    Approach (t+xs.length) z.x (z.x/256-edge) := by
  have start : Travel 0 s.x (s.x/256-left) s.x (s.x/256-left)
      (decide (s.velocity.units < 0)) := by
    rw [decide_eq_false (by omega)]
    exact .start
  have h := projects xs s left ready start
  rw [Nat.zero_add] at h
  exact ⟨t,_,_,xs.length,_,p,h,rfl⟩

end Speedrun.Warps.Scroll
#print axioms Speedrun.Warps.Scroll.approach
