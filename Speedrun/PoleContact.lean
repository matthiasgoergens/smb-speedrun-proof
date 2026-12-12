import Speedrun.PoleFall
import Speedrun.Friction

namespace Speedrun.World11.Castle

open NES

/-- Horizontal speed d in sixteenths, immediately before collision.
ImposeFriction either refreshes $0700 or is skipped. In the latter
case both speed and the recorded magnitude are carried over. -/
def Motion (s t : Fall) (d : Int) : Prop :=
  -40 ≤ d ∧ d ≤ 40 ∧
  (t.absolute = d.natAbs ∨ (t.absolute = s.absolute ∧ d = s.v / 256)) ∧
  d ≤ (max 0 s.v + 456) / 256 ∧
  (0 ≤ s.v → -2 ≤ d) ∧
  (s.blocked = true → 0 ≤ s.v → s.v ≤ 255 → 0 ≤ d)

theorem motion_of_update (s t : Fall) (v w : Velocity) (packed : s.v = v.units)
    (bounded : v.bounded false)
    (update : (w = v ∧ t.absolute = s.absolute) ∨
      ∃ mode fast intro turn mask,
        (s.blocked = true → mask.val < 2) ∧
        w = v.friction (physics false mode fast intro turn) mask ∧
        t.absolute = (signedByte w.speed).natAbs) :
    Motion s t (signedByte w.speed) := by
  unfold Motion
  rw [packed]
  rcases update with ⟨rfl, stale⟩ | ⟨mode, fast, intro, turn, mask, blocked, rfl, fresh⟩
  · simp only [Velocity.bounded, speedLimit, Bool.false_eq_true, ↓reduceIte] at bounded
    unfold Velocity.units
    omega
  · have cap := v.friction_bounded false mode fast intro turn mask bounded
    have gain := v.friction_gain mode fast intro turn mask bounded
    have brake := v.friction_brake mode fast intro turn mask bounded
    simp only [Velocity.bounded, speedLimit, Bool.false_eq_true, ↓reduceIte] at cap
    refine ⟨cap.1, cap.2, .inl fresh, ?_, fun h => (brake h).1,
      fun b h low => (brake h).2 low (blocked b)⟩
    unfold Velocity.units at gain ⊢
    omega

/-- In the deep-foot band Y = 165..175, only constrain outputs that
reach X = 3156 or further. They require a foot contact. At zero
speed an airborne update retains moving direction. -/
def FootContact (s t : Fall) (d : Int) : Prop :=
  t.x < -512 ∨
  Motion s t d ∧ -512 ≤ s.x + 16*d ∧
  t.left = (if d = 0 then s.left else decide (d < 0)) ∧
  t.x = s.x + 16*d + (if t.left then 256 else -256) ∧
  0 ≤ t.v ∧ t.v ≤ 255 ∧ t.blocked = t.left

/-- The side check on landing or on the ground always uses the right
side of the player. A negative speed avoids the one-pixel push. -/
def SideContact (s t : Fall) (d : Int) : Prop :=
  t.x < -768 ∨
  Motion s t d ∧
  t.x = s.x + 16*d - (if 0 ≤ d then 256 else 0) ∧
  t.v ≤ 255

instance (s t : Fall) (d : Int) : Decidable (Motion s t d) := by
  unfold Motion
  infer_instance

instance (s t : Fall) (d : Int) : Decidable (FootContact s t d) := by
  unfold FootContact
  infer_instance

instance (s t : Fall) (d : Int) : Decidable (SideContact s t d) := by
  unfold SideContact
  infer_instance

/-- The previous push resets horizontal speed whenever the end of the
tick is still inside the foot column. -/
def Reset (s : Fall) : Prop := -512 ≤ s.x → 0 ≤ s.v ∧ s.v ≤ 255

theorem foot_project (init : Reset s) (h : FootContact s t d) :
    Foot s t ∧ Reset t := by
  rcases h with far | ⟨⟨lo, hi, update, accel, brake, mask⟩, touch, dir, pos, a, b, eq⟩
  · exact ⟨.inl far, fun _ => by omega⟩
  refine ⟨.inr ⟨⟨a,b,eq,?_⟩, ?_⟩, fun _ => ⟨a,b⟩⟩
  · split at dir <;> split at pos <;> simp_all <;> omega
  · intro deep
    obtain ⟨zero, stop⟩ := init deep
    have delta : -2 ≤ d ∧ d ≤ 2 := by omega
    constructor
    · intro right
      rw [right] at pos
      simp at pos
      omega
    · intro fast
      have stationary : d = 0 := by omega
      simp [stationary] at dir
      exact ⟨by omega, dir⟩

theorem side_project (init : Reset s) (h : SideContact s t d) :
    Floor s t := by
  rcases h with far | ⟨⟨lo, hi, update, accel, brake, mask⟩, pos, stop⟩
  · exact .inl far
  refine .inr ⟨stop, by split at pos <;> omega, ?_⟩
  intro deep
  obtain ⟨zero, low⟩ := init deep
  have delta : -2 ≤ d ∧ d ≤ 2 := by omega
  constructor
  · cases eq : s.blocked <;> simp [eq] at mask ⊢ <;> split at pos <;> omega
  · intro _ _
    omega

structure Descent where
  player : Fall
  y : Int

def Descend (s t : Descent) : Prop :=
  165 ≤ t.y ∧ t.y ≤ 175 ∧ s.y + 4 ≤ t.y ∧ ∃ d, FootContact s.player t.player d

theorem project_descent (run : Runs Descend k start finish)
    (outside : start.player.x < -512) :
    Runs Foot k start.player finish.player ∧ Reset finish.player ∧
    (k = 0 ∨ 161 + 4 * (k : Int) ≤ finish.y ∧ finish.y ≤ 175) := by
  induction run with
  | zero => exact ⟨.zero _, fun _ => by omega, .inl rfl⟩
  | tick _ edge ih =>
    obtain ⟨prev, reset, height⟩ := ih outside
    obtain ⟨low, high, drop, d, contact⟩ := edge
    obtain ⟨step, next⟩ := foot_project reset contact
    exact ⟨.tick prev step, next, .inr ⟨by omega, high⟩⟩

theorem projected_landing (run : Runs Descend k start finish)
    (outside : start.player.x < -512) (land : SideContact finish.player a d)
    (waits : Runs Floor n a b) : Launch b := by
  obtain ⟨steps, reset, height⟩ := project_descent run outside
  exact wait_on_floor waits (landing steps outside (by omega) (side_project reset land))

/-- The two immediate rising grabs considered here. Later grabs and
alternative ways of ending the level need independent bounds. -/
def RisingGrab (s : Fall) (h : History) : Prop :=
  (25 ≤ s.absolute ∧ ∃ b, BaseStep s.toHop b ∧ GrabStep b h) ∨
  ∃ b c, BaseStep s.toHop b ∧ BaseStep b c ∧ GrabStep c h

theorem descent_deadline (run : Runs Descend k start finish)
    (outside : start.player.x < -512) (land : SideContact finish.player a d)
    (waits : Runs Floor n a b) (grab : RisingGrab b h)
    (route : Route.PipeRoute first bonus last walk load)
    (earlier : load < 1942) (underground : 111 ≤ bonus)
    (ordinary : h.atDoor walk) : last ≤ 239 := by
  have launch := projected_landing run outside land waits
  rcases grab with ⟨fast, _, one, two⟩ | ⟨_, _, one, two, three⟩
  · exact False.elim (no_fast_grab launch fast one two)
  rcases improvement_cases h route earlier underground ordinary with short | fast
  · exact short
  · exact False.elim (no_fast_walk launch one two three fast.2.2.2.2)

end Speedrun.World11.Castle

#print axioms Speedrun.World11.Castle.foot_project
#print axioms Speedrun.World11.Castle.motion_of_update
#print axioms Speedrun.World11.Castle.side_project
#print axioms Speedrun.World11.Castle.projected_landing
#print axioms Speedrun.World11.Castle.descent_deadline
