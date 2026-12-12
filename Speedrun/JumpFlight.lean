import Speedrun.Descent

namespace Speedrun.World11.Descent

open Jump

/-- Packed vertical state before background collision. The hold
count includes the launch update. Once released the higher gravity
remains in effect even if A is pressed again. -/
structure Flight where
  y : Int
  v : Int
  hold : Nat
  deriving DecidableEq, Repr

def init (c : Class) (ground : Int) (hold : Nat) : Flight :=
  ⟨ground * 256, launch c, hold⟩

def step (c : Class) (s : Flight) : Flight :=
  let g := gravity c (if s.v < 0 ∧ 0 < s.hold then 0 else 1)
  let w := s.v + g
  ⟨s.y+s.v, if 1024 ≤ w ∧ 128 ≤ w % 256 then 1024 else w, s.hold-1⟩

def flight (c : Class) (ground : Int) (hold : Nat) : Nat → Flight
  | 0 => init c ground hold
  | n+1 => step c (flight c ground hold n)

theorem update (c : Class) (s : Flight) (i : Nat)
    (first : i = 0 → s.v < 0 ∧ 0 < s.hold) :
    (step c s).y = s.y+s.v ∧ (step c s).v ≤ s.v + gravity c i ∧
    (0 ≤ s.v → min 1024 (s.v + minimum c) ≤ (step c s).v) := by
  cases c <;> simp only [minimum, step, gravity] <;>
    repeat' split
  all_goals simp_all <;> omega

theorem flight_band (c : Class) (ground : Int) (hold first k : Nat)
    (floor : ground ≤ 176) (pressed : 0 < hold)
    (fall : 0 ≤ (flight c ground hold first).v)
    (deep : ∀ j < k, 165*256 ≤ (flight c ground hold (first+j)).y ∧
      (flight c ground hold (first+j)).y < 176*256) : Band k := by
  refine from_jump c (fun i => (flight c ground hold i).y)
    (fun i => (flight c ground hold i).v) first ?_ rfl ?_ fall deep
  · simp only [flight,init]
    omega
  · intro i _
    exact update c _ i (by
      rintro rfl
      exact ⟨by change launch c < 0; cases c <;> decide, pressed⟩)

end Speedrun.World11.Descent

#print axioms Speedrun.World11.Descent.flight_band
