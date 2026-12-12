import Speedrun.PoleHop

namespace Speedrun.World11.Castle

/-- Sample at the end of a falling update. The two direction fields
encode moving left and a masked Left button on the following tick. -/
structure Fall extends Hop where
  absolute : Nat
  left : Bool
  blocked : Bool

/-- The right foot reaches the base at X = 3156. A deep foot collision
uses moving direction to choose a one-pixel push. It resets integer
speed and masks the button in the direction of the collision. -/
def Foot (s t : Fall) : Prop :=
  t.x < -512 ∨
  (0 ≤ t.v ∧ t.v ≤ 255 ∧ t.blocked = t.left ∧
    if t.left then -512 ≤ t.x - 256 ∧ t.x ≤ s.x + 256
    else t.x ≤ s.x + 640 - 256) ∧
  (-512 ≤ s.x →
    (t.left = false → t.x ≤ s.x + 32 - 256) ∧
    (25 ≤ t.absolute → 25 ≤ s.absolute ∧ t.left = s.left))

/-- After a push to the right, Left is masked. Zero speed can no
longer become negative on the next update. Otherwise a negative
speed still costs at least one sixteenth of a pixel. -/
def Floor (s t : Fall) : Prop :=
  t.x < -768 ∨
  t.v ≤ 255 ∧ t.x ≤ s.x + 640 - 256 ∧
  (-512 ≤ s.x → (t.x ≤ s.x + 32 - 256 ∨ (s.blocked = false ∧ t.x ≤ s.x - 16)) ∧
    (0 ≤ t.x → 25 ≤ t.absolute → 25 ≤ s.absolute))

/-- Starting outside the base, first contact must be rightward.
Subsequent leftward motion may earn a one-pixel push but it must
refresh the absolute speed to a small value. -/
def Limit (k : Nat) (s : Fall) : Prop :=
  s.x < -512 ∨
  (s.x ≤ -385 + 256 * (k : Int) ∧
   (s.blocked = false → s.x ≤ -97) ∧
   (25 ≤ s.absolute → s.left = false ∧ s.x ≤ -129))

theorem foot_limit (run : Runs Foot k start finish)
    (outside : start.x < -512) (short : k ≤ 3) : Limit k finish := by
  induction run with
  | zero => exact .inl outside
  | @tick n a b c _ step ih =>
    have prev := ih outside (by omega)
    unfold Limit at *
    rcases step with shallow | ⟨⟨lo, hi, mask, jump⟩, after⟩
    · exact .inl shallow
    rw [mask]
    by_cases deep : -512 ≤ b.x
    · obtain ⟨push, stale⟩ := after deep
      cases h : c.left <;> cases l : b.left <;> simp [h, l] at prev jump push stale ⊢ <;> omega
    · cases h : c.left <;> simp [h] at mask jump ⊢ <;> omega

def Launch (s : Fall) : Prop :=
  s.x ≤ 159 ∧ (s.x < -768 ∨ s.v ≤ 255) ∧ (25 ≤ s.absolute → s.x < 0)

theorem landing (run : Runs Foot k start finish)
    (outside : start.x < -512) (short : k ≤ 3) (land : Floor finish a) :
    Launch a := by
  have prev := foot_limit run outside short
  unfold Limit at prev
  unfold Launch
  rcases land with far | ⟨stop, delta, wall⟩
  · omega
  by_cases deep : -512 ≤ finish.x
  · obtain ⟨push, stale⟩ := wall deep
    cases eq : finish.blocked <;> simp [eq] at prev push <;> omega
  · omega

theorem wait_on_floor (run : Runs Floor k a b) (init : Launch a) : Launch b := by
  induction run with
  | zero => exact init
  | @tick n s t u _ step ih =>
    have prev := ih init
    unfold Launch at *
    rcases step with far | ⟨stop, delta, wall⟩
    · omega
    by_cases deep : -512 ≤ t.x
    · obtain ⟨push, stale⟩ := wall deep
      omega
    · omega

/-- A two-tick fast jump would need a retained absolute speed of at least
25 at launch. The floor states above never have it at the required X. -/
theorem no_fast_grab (init : Launch a) (fast : 25 ≤ a.absolute)
    (one : BaseStep a.toHop b) (two : GrabStep b h) : False := by
  have depth := fast_hop_depth a.toHop b h one two
  unfold Launch at init
  omega

theorem no_fast_walk (init : Launch a)
    (one : BaseStep a.toHop b) (two : BaseStep b c) (three : GrabStep c h) :
    ¬ h.fastWalk :=
  slow_hop a.toHop b c h (by have := init.1; omega) init.2.1 one two three

end Speedrun.World11.Castle

#print axioms Speedrun.World11.Castle.landing
#print axioms Speedrun.World11.Castle.wait_on_floor
#print axioms Speedrun.World11.Castle.no_fast_grab
#print axioms Speedrun.World11.Castle.no_fast_walk
