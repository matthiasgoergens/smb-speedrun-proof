import Speedrun.AccelModel

namespace Speedrun.Warps.Recovery
open World11.Accel

/-- Local conditions on a collision-free recovery update. Preserve only
the upper bounds, allowing weaker acceleration, braking and skid resets.
At subpixel speeds the selector may still see stale speed information. -/
structure Step (v w : Int) (face next : Nat) : Prop where
  gain : w ≤ max v 0 + 456
  right : 256 ≤ v → v < 6400 → face = 1 → w ≤ v + 228
  turn : 256 ≤ v → v < 6400 → next ≠ 1 → w ≤ v + 416

/-- Extra restrictions on a ground update. The first applies to
the speed byte and movement direction left by a push to the right. -/
structure Ground (v w : Int) (moving face next : Nat) : Prop where
  first : 0 ≤ v → v ≤ 255 → moving = 2 → w ≤ 456
  skid : 256 ≤ v → v < 2816 → next ≠ 1 → w ≤ 456 ∨ (face ≠ 1 ∧ w ≤ v)

/-- The effective friction buttons can differ from the raw buttons
used by the selector and facing update. Only the upper gain matters. -/
theorem ofGain (r : Rule k s t m u a p) (gain : w ≤ max (u+a) 0) :
    Step s.v w s.face t.face := by
  have size := r.size
  have reset := r.reset
  refine ⟨by omega,?_,?_⟩
  · intro pos _ face
    have ad := r.adder
    simp only [r.direction pos,face,↓reduceIte] at ad
    split at ad <;> repeat' split at ad
    all_goals omega
  · intro pos low away
    have walk : p ≠ NES.Pace.run := by
      intro run
      have sel := r.run run
      have dir := r.direction pos
      have face := r.facing
      split at sel
      · omega
      · rename_i ground
        simp [ground,sel,dir] at face
        contradiction
    have ad := r.adder
    simp only [walk,↓reduceIte] at ad
    repeat' split at ad
    all_goals omega

theorem ofRule (r : Rule k s t m u a p) : Step s.v t.v s.face t.face :=
  ofGain r r.gain.1

theorem ofFrame (s : Frame) (i : Input) (ready : s.Ready) :
    Step s.velocity.units (s.next i).velocity.units s.face (s.next i).face :=
  ofRule (s.rule i 22 ready (by omega))

/-- Local indices start at the end of the final push. The first
friction call may use any table. No further net forward corrections. -/
structure Trace (x : Nat → Int) (b n : Nat) (v : Nat → Int) (f : Nat → Nat) : Prop where
  start : v 0 ≤ 255
  step : ∀ i < n, Step (v i) (v (i+1)) (f i) (f (i+1))
  move : ∀ i < n, x (b+i+1) - x (b+i) ≤ max 0 (16*(v (i+1)/256))

/-- The extra 40 units from a doubled running gain cannot pile up.
A move ending with a different facing can use at most 416 once
the incoming speed is positive and below the airborne run threshold. -/
theorem Trace.early (r : Trace x b n v f) (time : i ≤ n) (low : i ≤ 15) :
    v i ≤ 335 + 416*(i : Int) ∧ (f i ≠ 1 → v i ≤ 295 + 416*(i : Int)) := by
  induction i with
  | zero => have := r.start; omega
  | succ i ih =>
    obtain ⟨upper,away⟩ := ih (by omega) (by omega)
    have s := r.step i time
    have gain := s.gain
    have right := s.right
    have turn := s.turn
    omega

def limit (i : Nat) : Int :=
  335 + 416*min 15 ((i : Int)+1) + 456*max 0 ((i : Int)-14)

theorem Trace.speed (r : Trace x b n v f) (time : i < n) :
    v (i+1) ≤ limit i := by
  unfold limit
  induction i with
  | zero => have := r.early (i := 0+1) time (by omega); omega
  | succ i ih =>
    by_cases h : i.succ+1 ≤ 15
    · have := r.early (i := i+1+1) time h
      omega
    · have := ih (by omega)
      have := (r.step i.succ time).gain
      rw [Nat.succ_eq_add_one] at *
      omega

end Speedrun.Warps.Recovery
#print axioms Speedrun.Warps.Recovery.ofFrame
#print axioms Speedrun.Warps.Recovery.Trace.speed
