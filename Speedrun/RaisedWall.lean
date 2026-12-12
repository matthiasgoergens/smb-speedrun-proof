import Speedrun.Raised

namespace Speedrun.Warps.Raised
open NES World11.Accel

/-- Right may be masked by the preceding collision. Allow either
facing and either friction table, coasting and a ground skid reset. -/
inductive Drive (v : Int) (blocked air : Bool) : Int → Prop where
  | coast : Drive v blocked air v
  | friction (u : Velocity) (p : Pace) (hot turn : Bool) (m : Fin 4)
      (range : u.bounded false) (land : p ≠ .swim)
      (base : u.units = v ∨ (air = false ∧ u.units = 0))
      -- The saved magnitude can still select running after a wall stop.
      (mode : air = true → 256 ≤ v → v < 6400 → p = .walk)
      (filter : blocked = true → m.val % 2 = 0) :
      Drive v blocked air (u.friction (physics false p hot false turn) m).units

theorem Drive.gain (d : Drive v blocked air w) : w ≤ max 0 v + 456 := by
  cases d with
  | coast => omega
  | friction u p hot turn m range land base =>
    have := Velocity.friction_gain u p hot false turn m range
    omega

theorem Drive.flying (d : Drive v blocked true w) (slow : v < 6400) :
    w ≤ max 711 (v + 416) ∧ w ≤ max 0 (v+456) := by
  cases d with
  | coast => omega
  | friction u p hot turn m range land base mode =>
    simp at base
    have := (friction_change u p hot turn m land range).gain
    have cap : (physics false p hot false turn).adder ≤ 456 := by
      cases p <;> cases hot <;> cases turn <;> decide
    by_cases low : 256 ≤ v
    · have a : (physics false p hot false turn).adder ≤ 416 := by
        rw [mode rfl low slow]
        cases hot <;> cases turn <;> decide
      omega
    omega

/-- Friction at speed byte zero with the right bit cleared either
leaves the fraction alone or subtracts the adder. -/
theorem Drive.stop (d : Drive v true air w) (lo : 0 ≤ v) (hi : v ≤ 255) :
    w ≤ 255 := by
  cases d with
  | coast => omega
  | friction u p hot turn m range land base mode filter =>
    have zero : u.speed.val = 0 := by
      simp only [Velocity.units,signedByte] at base
      split at base <;> omega
    let ph := physics false p hot false turn
    have limits := physics_limits false p hot false turn
    simp only [speedLimit, Bool.false_eq_true, ↓reduceIte] at limits
    have eq := (Velocity.adjust_exact u ph false (by simp [signedByte,zero])
      (by unfold ph; omega) (by unfold ph; omega) (by unfold ph; omega)).1
    change (u.friction ph m).units ≤ 255
    unfold Velocity.friction
    split
    · omega
    · have no : decide (m.val % 2 = 1) = false := by simp [filter rfl]
      rw [no]
      change 256 * signedByte (u.adjust ph false).speed +
        ((u.adjust ph false).force.val : Int) ≤ 255
      simp only [Bool.false_eq_true,↓reduceIte] at eq
      have : signedByte ph.left < 0 := limits.2.1
      omega

/-- The pre-collision X coordinate includes the high speed byte.
On a right wall, negative movement keeps its speed. A push
subtracts one pixel and clears the high byte. -/
inductive Response (x w : Int) (t : State) (blocked : Bool) : Prop where
  | clear (left : x < 2419*256) (pos : t.x = x) (speed : t.v = w) :
      Response x w t blocked
  | away (negative : w < 0) (pos : t.x = x) (speed : t.v = w) :
      Response x w t blocked
  | push (forward : 0 ≤ w) (pos : t.x = x-256)
      (stop : 0 ≤ t.v ∧ t.v ≤ 255) (mask : blocked = true) :
      Response x w t blocked

def Move (s : State) (b : Bool) (t : State) (c : Bool) :=
  ∃ w, Drive s.v b t.air w ∧ Response (s.x+16*(w/256)) w t c

/-- If the first move pulls clear to the left, positive integer
speed on the second move recovers at least the lost distance.
Otherwise the first wall push has masked Right. -/
theorem second (contact : 2419*256 ≤ a.x) (one : Move a b s c)
    (two : Move s c t d) (air : s.v < 0 → t.air = true) : t.v ≤ 255 := by
  obtain ⟨v,_,r⟩ := one
  obtain ⟨w,drive,out⟩ := two
  cases r with
  | push forward pos stop mask =>
    subst c
    have := drive.stop stop.1 stop.2
    cases out <;> omega
  | clear left pos speed | away left pos speed =>
    have neg : s.v < 0 := by omega
    rw [air neg] at drive
    have := (drive.flying (by omega)).2
    cases out <;> omega

private theorem move_bound (step : Move s b t c) (slow : s.v ≤ n) (nz : 0 ≤ n)
    (cap : n+456 < 4096) (near : s.x < 2423*256) :
    t.x < 2423*256 ∧ t.v ≤ n+456 := by
  obtain ⟨w,d,r⟩ := step
  have := d.gain
  cases r <;> omega

private theorem rise_bound (step : Move s b t c) (air : t.air = true)
    (slow : s.v ≤ n) (floor : 295 ≤ n) (cap : n < 6400) : t.v ≤ n+416 := by
  obtain ⟨w,d,r⟩ := step
  rw [air] at d
  have := (d.flying (by omega)).1
  cases r <;> omega

theorem five (contact : 2419*256 ≤ a.x) (near : a.x < 2423*256) (stopped : a.v ≤ 255)
    (one : Move a b s c) (two : Move s c t d) (three : Move t d u e)
    (four : Move u e v f) (five : Move v f z g)
    (air : s.v < 0 → t.air = true) (rise : v.air = true) (last : z.air = true) :
    Start z := by
  have slow := second contact one two air
  obtain ⟨sx,sv⟩ := move_bound one stopped (by decide) (by decide) near
  have tx := (move_bound two sv (by decide) (by decide) sx).1
  obtain ⟨ux,uv⟩ := move_bound three slow (by decide) (by decide) tx
  have vx := (move_bound four uv (by decide) (by decide) ux).1
  have vv := rise_bound four rise uv (by decide) (by decide)
  obtain ⟨w,d,r⟩ := five
  rw [last] at d
  have := (d.flying (by omega)).1
  cases r with
  | clear => left; unfold releaseLimit; split <;> omega
  | away | push => right; omega

end Speedrun.Warps.Raised
#print axioms Speedrun.Warps.Raised.five
