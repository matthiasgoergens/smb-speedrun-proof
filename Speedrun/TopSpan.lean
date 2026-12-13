import Speedrun.LowerPassage

namespace Speedrun.Warps.Skid
open Selector NES World11.Descent World11.Jump

/-- The two endpoints of a free descent suffice. The first probe
is already falling and the last is still in the top foot band. -/
theorem topSpan (c : Class) (origin : Int) (hold delay age : Nat)
    (height : origin ≤ 185) (lo : 1 ≤ hold) (hi : hold ≤ 32)
    (start : 117*256 ≤ (flight c origin hold delay).y)
    (down : 0 ≤ (flight c origin hold delay).v)
    (last : (flight c origin hold (delay+age)).y < 128*256) : age < 8 := by
  let q := fun k ↦ flight c origin hold (delay+k)
  have next (k : Nat) : q (k+1) = World11.Descent.step c (q k) := by
    unfold q
    rw [← Nat.add_assoc,flight]
  have falls (k : Nat) : 117*256 ≤ (q k).y ∧ 0 ≤ (q k).v := by
    induction k with
    | zero => exact ⟨start,down⟩
    | succ k prev =>
      have rate : 96 ≤ minimum c := by cases c <;> decide
      have := (update c (q k) 1 (by omega)).2.2 prev.2
      rw [next]
      exact ⟨by change 117*256 ≤ (q k).y + (q k).v; omega,by omega⟩
  have bound (k : Nat) (time : k ≤ age) : (q k).y ≤ (q age).y := by
    clear last
    induction time with
    | refl => omega
    | @step j _ ih =>
      rw [Nat.succ_eq_add_one,next]
      have := falls j
      change (q k).y ≤ (q j).y + (q j).v
      omega
  apply Nat.lt_of_not_ge
  intro long
  apply noNineProbes c origin hold delay height lo hi
  intro k time
  change 117*256 ≤ (q k).y ∧ 1280 ≤ (q k).y%4096 ∧ 0 ≤ (q k).v
  have := falls k
  have := bound k (by omega)
  change (q age).y < 128*256 at last
  omega

/-- A landing below the top, followed by any number of jumps,
waits and falls under the bricks. -/
inductive FromLower (rom : ROM) : LowerState → Prop
  | enter (start : u.belowTop) : FromLower rom u
  | move (prior : FromLower rom u) (step : LowerUpdate rom u w air) : FromLower rom w

theorem FromLower.inside (code : PairCode rom) (brick : LowerHeadCode rom)
    (path : FromLower rom u) : u.belowTop := by
  induction path with
  | enter start => exact start
  | move _ step ih => exact (step.belowTop code brick ih).1

/-- Time is measured from just before crossing pixel 469 until
the final drift update. The initial and final probes are one
interval closer together. Allow a fresh jump after a later landing. -/
def SpanHistory (rom : ROM) (u : LowerState) (ticks : Nat) :=
  (∃ c origin hold delay, origin ≤ 185 ∧ 1 ≤ hold ∧ hold ≤ 32 ∧
    117*256 ≤ (flight c origin hold delay).y ∧ 0 ≤ (flight c origin hold delay).v ∧
    (flight c origin hold (delay+(ticks-1))).y/256 = u.y) ∨
  FromLower rom u ∨
  ∃ c hold age, 1 ≤ hold ∧ hold ≤ 32 ∧ 0 < age ∧ age+2 ≤ ticks ∧
    (flight c 128 hold age).y/256 = u.y ∧ 0 ≤ (flight c 128 hold age).v

def TopSpan (rom : ROM) (x : Nat → Int) (a b : Nat) (u : LowerState) :=
  ∀ i, a+1 ≤ i → i < b → x i < 469*256 →
    (∀ j, i < j → j ≤ b → 469*256 ≤ x j) →
    x b - x i ≤ 256*((b : Int)-i) ∧ (i+9 ≤ b → SpanHistory rom u (b-i))

/-- The endpoint can also be the update immediately before a landing. -/
theorem TopSpan.before (code : PairCode rom) (brick : LowerHeadCode rom)
    (len : a+1 ≤ b) (cap : b ≤ a+16)
    (right : x (a+1) < 469*256) (low : 117 ≤ u.y) (high : u.y < 128)
    (path : TopSpan rom x a b u) : x b < 477*256 := by
  obtain ⟨i,start,time,left,after⟩ := lastBelow (b := b) (by omega) right
  by_cases eq : i = b
  · subst i; omega
  obtain ⟨travel,history⟩ := path i start (by omega) left after
  apply Int.lt_of_not_ge
  intro far
  rcases history (by omega) with ⟨c,o,h,d,limit,lo,hi,first,down,last⟩ |
    lower | ⟨c,h,j,lo,hi,age,duration,last,down⟩
  · have := topSpan c o h d (b-i-1) limit lo hi first down (by omega)
    omega
  · rcases lower.inside code brick with ground | falling <;> omega
  have := (topArc c h j lo hi (by omega)).1 age
  omega

theorem TopSpan.release (code : PairCode rom) (brick : LowerHeadCode rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (right : x (a+1) < 469*256) (low : 117 ≤ u.y) (high : u.y < 128)
    (path : TopSpan rom x a b u) : x b < 477*256 := by
  have len := candidate.1.2.2.1
  have cap := (shortlist candidate opening).1
  exact path.before code brick (by omega) (by omega) right low high

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.TopSpan.release
