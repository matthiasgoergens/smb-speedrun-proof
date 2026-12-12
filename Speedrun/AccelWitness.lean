import Speedrun.AccelRoute

namespace Speedrun.World11.Accel

/-- Zero-based calls. Tap A on calls 1 and 24. The first jump lands
on call 21 with neutral input. -/
def controls (k : Nat) : Input :=
  let pad := match k with
    | 0 => 3
    | 1 | 24 => 129
    | 21 => 0
    | 22 => 65
    | 23 => 2
    | _ => 1
  ⟨pad, k ≤ 1 || (22 ≤ k && k ≤ 24), (1 ≤ k && k ≤ 21) || 24 ≤ k⟩

def simulate : Nat → Frame
  | 0 => initial
  | k+1 => (simulate k).next (controls k)

private def trace (k : Nat) : Frame :=
  if k ≤ 32 then simulate k else { initial with x := (Dash.witness k).x }

set_option maxRecDepth 8192 in
private theorem joinPos : (simulate 32).x = (Dash.witness 32).x := by decide +kernel

def witness : Route 368 where
  path := trace
  input := controls
  start := rfl
  step := by
    intro k _ short
    simp [trace,show k+1 ≤ 32 by omega,show k ≤ 32 by omega,simulate]
  floor := by
    intro k _ early air ground
    have zero : k = 0 := by
      simp only [controls] at ground
      by_cases first : 1 ≤ k
      · simp [first,show k ≤ 21 by omega] at ground
      · omega
    subst k
    contradiction
  tailCap := by
    intro k hk late
    have atTick : (trace k).x = (Dash.witness k).x := by
      unfold trace
      split
      · have : k = 32 := by omega
        subst k
        exact joinPos
      · rfl
    rw [atTick]
    simp only [trace,show ¬k+1 ≤ 32 by omega,↓reduceIte]
    exact (Dash.witness_steps k hk).1

theorem pipe_optimal :
    (∃ r : Route 368, atBonusPipe (r.path 368).x.toNat) ∧
    ∀ n (r : Route n), atBonusPipe (r.path n).x.toNat → 368 ≤ n :=
  ⟨⟨witness, by unfold atBonusPipe; decide⟩, fun _ r => r.lower⟩

end Speedrun.World11.Accel

#print axioms Speedrun.World11.Accel.pipe_optimal
