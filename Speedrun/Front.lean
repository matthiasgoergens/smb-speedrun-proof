import Speedrun.FirstHop

namespace Speedrun.Warps.Front

/-- Last-room positions in subpixels. Allow a different dash witness at
every tick, subject to the same deadline for reaching the axe. -/
structure Pace (x : Nat → Int) : Prop where
  reach : ∀ i, 32 ≤ i → i ≤ 244 → CastleRuns.Run i (x i - 4152*256)
  deadline : ∀ i, 32 ≤ i → i ≤ 244 → 4804*256 ≤ x i + 640*(278-(i : Int))

/-- Right edge of the screen with the player 112 pixels from the left. -/
def right (x : Nat → Int) (i : Nat) := x i / 256 + 143

def First (x : Nat → Int) (limit t : Nat) :=
  32 ≤ t ∧ t ≤ 244 ∧ (∀ i, 32 ≤ i → i < t → right x i < limit) ∧
    limit ≤ right x t

theorem spawn (p : Pace x) (b : First x 4672 t) : FirstHop.Spawn t := by
  unfold First right at b
  refine ⟨b.1,b.2.1,x,p.reach,p.deadline,?_,by omega⟩
  intro i lo hi
  have := b.2.2.1 i lo hi
  omega

/-- Record 51 is 32 pixels before record 53. The bridge from the
first allocation to the second needs at most 13 ticks of occupancy. -/
theorem windows (p : Pace x) (a : First x 4640 u) (b : First x 4672 t) :
    (u = 155 ∨ u = 156) ∧ t = 168 ∧ t ≤ u+13 ∧
    4640 ≤ right x u ∧ right x u ≤ 4643 ∧
    4672 ≤ right x t ∧ right x t ≤ 4673 := by
  have eq := FirstHop.spawn_time (spawn p b)
  have := CastleRuns.run_bound (p.reach u a.1 a.2.1)
  have := CastleRuns.run_bound (p.reach t b.1 b.2.1)
  have := p.deadline 156 (by decide) (by decide)
  unfold First right at a b
  unfold right
  by_cases late : 156 < u
  · have := a.2.2.1 156 (by decide) late
    omega
  omega

/-- Both thresholds occur on a common trajectory in the relaxation. -/
theorem examplePath : ∃ x, Pace x ∧ First x 4640 155 ∧ First x 4672 168 := by
  refine ⟨fun i => 4152*256 + 640*(i : Int)-10736,⟨?_,?_⟩,?_,?_⟩
  · intro i lo hi
    exact CastleRuns.run_ok lo (by omega) (by dsimp; omega)
  · intro i lo hi
    dsimp
    omega
  all_goals
    refine ⟨by decide,by decide,?_,by decide⟩
    intro i lo hi
    unfold right
    dsimp
    omega

theorem laterPath : ∃ x, Pace x ∧ First x 4640 156 ∧ First x 4672 168 := by
  refine ⟨fun i => 4804*256 - 640*(278-(i : Int)),⟨?_,?_⟩,?_,?_⟩
  · intro i lo hi
    exact CastleRuns.run_ok lo (by omega) (by dsimp; omega)
  · intro i lo hi
    dsimp
    omega
  all_goals
    refine ⟨by decide,by decide,?_,by decide⟩
    intro i lo hi
    unfold right
    dsimp
    omega

end Speedrun.Warps.Front
