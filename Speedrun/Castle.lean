import Speedrun.RouteClock

namespace Speedrun.World11.Castle

/-- Horizontal history retained through the two ordinary side changes.
Direction is $45, absolute speed $0700 and running flag $0703. -/
structure History where
  direction : Fin 4
  absolute : Fin 256
  running : Bool
  fraction : Fin 256
  deriving Repr

structure Profile where
  left : Bool
  firstFast : Bool
  nextFast : Bool

def History.profile (s : History) : Profile :=
  ⟨s.direction == 2, s.running || s.absolute.val ≥ 33,
    s.absolute.val ≥ 28 || (s.direction != 1 && s.running)⟩

/-- Packed velocity before clipping. Facing left at dismount doubles
friction unless movement is also left. In the latter case tick one
gives zero integer speed and the next skid clears the low byte.
Once facing and movement agree, normal walking adds 152 per tick. -/
def Profile.raw (p : Profile) (n : Nat) : Nat :=
  let a := if p.firstFast then 208 else 152
  let b := if p.nextFast then 208 else 152
  match n with
  | 0 => 0
  | 1 => if p.left then a else 2*a
  | 2 => if p.left then 2*b else 2*a + b
  | k+3 => (if p.left then 3*b else 2*a + b + 152) + k*152

/-- Rightward displacement up to the first collision, in 1/256 pixel.
Clipping to walking speed affects only the high byte. -/
def Profile.distance (p : Profile) : Nat → Nat
  | 0 => 0
  | k+1 => p.distance k + 16 * min 24 (p.raw (k+1) / 256)

theorem Profile.monotone (p : Profile) (h : m ≤ n) : p.distance m ≤ p.distance n := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [distance]; omega

/-- Two climb waits of 24. X snaps to 3161, then advances 14 and 4.
The right side probe reaches tile 3280 at X = 3267, before the push. -/
def History.atDoor (s : History) (elapsed : Nat) : Prop :=
  (3267 - 3179) * 256 ≤ s.fraction.val + s.profile.distance (elapsed - 48)

def History.fastWalk (s : History) : Prop :=
  !s.profile.left ∧ s.profile.firstFast ∧
    (if s.profile.nextFast then 48 else 176) ≤ s.fraction.val

private theorem displacements (p : Profile) :
    p.distance 76 ≤ 22272 ∧
    p.distance 77 = (if p.left then (if p.nextFast then 22096 else 21680)
      else if p.firstFast then (if p.nextFast then 22480 else 22352)
      else if p.nextFast then 22208 else 22064) := by
  rcases p with ⟨l,f,g⟩
  cases l <;> cases f <;> cases g <;> decide +kernel

theorem History.minimum (s : History) (h : s.atDoor elapsed) : 125 ≤ elapsed := by
  by_cases early : elapsed < 125
  · have bound := s.profile.monotone (show elapsed - 48 ≤ 76 by omega)
    have cap := (displacements s.profile).1
    unfold atDoor at h
    omega
  · omega

theorem History.door_125 (s : History) : s.atDoor 125 ↔ s.fastWalk := by
  unfold atDoor fastWalk
  rw [show 125 - 48 = 77 by decide, (displacements s.profile).2]
  cases s.profile.left <;> cases s.profile.firstFast <;> cases s.profile.nextFast <;>
    simp <;> omega

end Speedrun.World11.Castle

#print axioms Speedrun.World11.Castle.History.minimum
#print axioms Speedrun.World11.Castle.History.door_125

namespace Speedrun.World11.Castle

/-- The timer loses another display unit when the last room goes from
240 ticks to 241. Both must be searched for a 125-tick castle walk. -/
theorem improvement_cases (s : History)
    (route : Route.PipeRoute first bonus last walk load)
    (earlier : load < 1942) (underground : 111 ≤ bonus)
    (ordinary : s.atDoor walk) :
    last ≤ 239 ∨
    (first = 368 ∧ bonus = 111 ∧ (last = 240 ∨ last = 241) ∧
      walk = 125 ∧ s.fastWalk) := by
  have minimum := s.minimum ordinary
  have budget := Route.earlier_budget route earlier
  have opening := Dash.pipe_optimal.2 first route.opening
  unfold Route.cost Route.drops at budget
  by_cases fast : last ≤ 239
  · exact .inl fast
  have eq : walk = 125 := by omega
  have threshold := s.door_125.mp (eq ▸ ordinary)
  exact .inr ⟨by omega, by omega, by omega, eq, threshold⟩

end Speedrun.World11.Castle

#print axioms Speedrun.World11.Castle.improvement_cases
