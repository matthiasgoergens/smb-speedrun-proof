import Speedrun.Castle

namespace Speedrun.World11.Castle

/-- Positions in subpixels relative to the start of the grab zone at
X = 3158. Velocity combines signed speed and the unsigned force byte. -/
structure Hop where
  x : Int
  v : Int

/-- One rising step alongside the solid pole base. At Y = 172 and
168, the small player's right side reaches the block at X = 3155.
ImpedePlayerMove subtracts one pixel for nonnegative speed and clears
the speed byte, retaining the force. -/
def BaseStep (s t : Hop) : Prop :=
  ∃ w : Int, w ≤ max 0 s.v + 456 ∧ w / 256 ≤ 40 ∧
    let x := s.x + 16 * (w / 256)
    if -768 ≤ x ∧ 0 ≤ w then
      t.x = x - 256 ∧ t.v = w % 256
    else t.x = x ∧ t.v = w

/-- On the third rise the side check hits the pole shaft. Changing
from negative to positive speed requires a fresh friction call, which
also overwrites the saved absolute speed. -/
def GrabStep (s : Hop) (h : History) : Prop :=
  ∃ w : Int, w ≤ max 0 s.v + 456 ∧ w / 256 ≤ 40 ∧
    let x := s.x + 16 * (w / 256)
    0 ≤ x ∧ x < 1024 ∧ h.fraction.val = (x % 256).toNat ∧
    (s.v < 0 → w / 256 ≤ 0 → h.direction = 2) ∧
    (s.v < 0 → 0 < w / 256 → h.direction = 1 ∧ (h.absolute.val : Int) = w / 256)

/-- A slow-class launch from at most 3158 + 191/256, with nonpositive
integer speed whenever already touching the wall, is too shallow
for the 125-tick walk. -/
theorem slow_hop (a b c : Hop) (h : History) (depth : a.x ≤ 191)
    (stop : a.x < -768 ∨ a.v ≤ 255)
    (one : BaseStep a b) (two : BaseStep b c) (three : GrabStep c h) :
    ¬ h.fastWalk := by
  obtain ⟨w, gain, cap, wall⟩ := one
  have first : b.x ≤ 175 ∧ (b.x < -768 ∨ b.v ≤ 255) := by
    dsimp only at wall
    split at wall <;> omega
  obtain ⟨u, gain₂, cap₂, wall₂⟩ := two
  obtain ⟨v, gain₃, cap₃, grab, zone, frac, left, fresh⟩ := three
  have negative : c.v < 0 ∧ c.x ≤ 159 := by
    dsimp only at wall₂
    split at wall₂ <;> omega
  by_cases stalled : v / 256 ≤ 0
  · have dir := left negative.1 stalled
    simp [History.fastWalk, History.profile, dir]
  · obtain ⟨dir, abs⟩ := fresh negative.1 (by omega)
    have low : h.absolute.val < 28 := by omega
    have small : h.fraction.val < 176 := by omega
    simp [History.fastWalk, History.profile, dir, Nat.not_le.mpr low]
    omega

/-- A fast-class jump passes Y = 166 on its second call. If that
call grabs the pole, the launch already needed a deep floor position.
Starting with zero or negative speed strengthens the requirement. -/
theorem fast_hop_depth (a b : Hop) (h : History)
    (one : BaseStep a b) (two : GrabStep b h) :
    -416 ≤ a.x ∧ (a.v ≤ 255 → 0 ≤ a.x) := by
  obtain ⟨w, gain, cap, wall⟩ := one
  obtain ⟨v, gain₂, cap₂, grab, _⟩ := two
  dsimp only at wall
  split at wall <;> omega

/-- Even the 241-tick option disappears with a shallow, slow launch.
The 239-tick target is still conditional on bonus duration and the
ordinary climb and walk sequence. -/
theorem slow_hop_deadline (a b c : Hop) (h : History)
    (depth : a.x ≤ 191) (stop : a.v ≤ 255)
    (one : BaseStep a b) (two : BaseStep b c) (three : GrabStep c h)
    (route : Route.PipeRoute first bonus last walk load)
    (earlier : load < 1942) (underground : 111 ≤ bonus)
    (ordinary : h.atDoor walk) : last ≤ 239 := by
  rcases improvement_cases h route earlier underground ordinary with short | fast
  · exact short
  · exact False.elim (slow_hop a b c h depth (.inr stop) one two three fast.2.2.2.2)

end Speedrun.World11.Castle

#print axioms Speedrun.World11.Castle.slow_hop
#print axioms Speedrun.World11.Castle.fast_hop_depth
#print axioms Speedrun.World11.Castle.slow_hop_deadline
