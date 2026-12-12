import Speedrun.AccelBytes
import Speedrun.Dash

namespace Speedrun.World11.Accel

open NES Dash

structure State where
  x : Int
  v : Int
  face : Nat
  moving : Nat
  hot : Bool
  air : Bool
  deriving Repr

def State.sample (s : State) : Sample :=
  ⟨s.x,s.v,if s.face = 1 then .right else if s.air then .jump else .other⟩

/-- The opening has no horizontal collision. Input is after the Down
filter. Allow either B or an active run timer on compatible ground
steps. Air is the movement routine used, even on the landing call. -/
structure Rule (k : Nat) (s t : State) (mask : Fin 4) (u a : Int) (mode : Pace) : Prop where
  direction : 256 ≤ s.v → s.moving = 1
  jump : k < 22 → s.air = true → s.face ≠ 1 → t.air = true
  facing : t.face = if t.air ∨ mask.val = 0 then s.face else mask.val
  reset : u = s.v ∨ (u = 0 ∧ -2816 < s.v ∧ s.v < 2816)
  skid : t.air = false → mask.val ≠ 0 → mask.val ≠ s.moving →
    0 ≤ s.v → s.v < 2816 → u = 0
  pace : mode = .run ∨ mode = .walk
  run : mode = .run → (if t.air then s.v < -6144 ∨ 6400 ≤ s.v else mask.val = s.moving)
  heat : t.hot = true → s.hot = true ∨ s.v < -6912 ∨ 7168 ≤ s.v
  adder : a = (if mode = .run then 228 else
    if s.hot ∨ s.v < -8192 ∨ 8448 ≤ s.v then 208 else 152) *
    (if s.face = s.moving then 1 else 2)
  friction : Change u t.v a mode mask ∨ (t.air = true ∧ mask.val = 0 ∧ t.v = u)
  position : t.x - s.x ≤ max 0 (16 * (t.v / 256))

structure Valid (k : Nat) (s : State) : Prop where
  rest : k = 0 → s.v = 0 ∧ s.moving = 0 ∧ s.hot = false ∧ s.face = 1
  cap : s.v ≤ 10495
  first : k = 1 → 0 < s.v → 256 ≤ s.v
  negative : -456*(k : Int) ≤ s.v
  cold : k < 22 → s.hot = true → 17 ≤ k ∧ s.v ≤ 456*(k : Int) - 13641
  upper : k < 32 → s.v ≤ ceiling k s.sample.kind

variable {k : Nat} {s t : State} {m : Fin 4} {u a : Int} {p : Pace}

theorem Rule.size (r : Rule k s t m u a p) : 152 ≤ a ∧ a ≤ 456 := by
  have ad := r.adder
  split at ad <;> repeat' split at ad
  all_goals omega

theorem Rule.bounds (r : Rule k s t m u a p) :
    t.v ≤ 10495 ∨ (t.air ∧ t.v = u) := by
  rcases r.friction with f | ⟨air,_,eq⟩
  · exact .inl f.cap
  · exact .inr ⟨air,eq⟩

theorem Rule.gain (r : Rule k s t m u a p) :
    t.v ≤ max (u+a) 0 ∧ min (u-a) 0 ≤ t.v ∧ t.v ≤ max (u+a) (-5889) := by
  rcases r.friction with f | ⟨_,_,eq⟩
  · exact ⟨f.gain,f.loss,f.recoil⟩
  · have := r.size; omega

theorem Valid.small (h : Valid k s) (early : k < 22) : s.v < 6400 := by
  have high := h.upper (by omega)
  cases cls : s.sample.kind <;> simp [ceiling,cls] at high <;> omega

theorem Rule.start (r : Rule 0 s t m u a p) (h : Valid 0 s) :
    t.v ≤ 304 ∧ (0 < t.v → 256 ≤ t.v) := by
  obtain ⟨zero,dir,cold,face⟩ := h.rest rfl
  have same : u = 0 := by have := r.reset; omega
  have gain := r.gain
  have ad := r.adder
  have size := r.size
  rcases r.friction with f | ⟨_,_,eq⟩
  · have rest := f.rest same
    rcases r.pace with run | walk
    · have sel := r.run run
      split at sel <;> omega
    · simp [walk,zero,cold,face,dir] at ad
      omega
  · omega

theorem Rule.positive (r : Rule k s t m u a p) (h : Valid k s)
    (large : (if k = 1 then 532 else 711) < t.v) :
    256 ≤ s.v ∧ u = s.v ∧ s.moving = 1 := by
  have := r.gain
  have := r.size
  have := r.reset
  have pos : 256 ≤ s.v := by
    split at large
    · exact h.first (by omega) (by omega)
    · omega
  exact ⟨pos,by omega,r.direction pos⟩

theorem Rule.early (r : Rule k s t m u a p) (h : Valid k s)
    (time : k < 22) : Dash.early k s.sample t.sample := by
  by_cases small : t.v ≤ (if k = 1 then 532 else 711)
  · exact .inl small
  right
  obtain ⟨pos,eq,dir⟩ := r.positive h (by omega)
  have hi := h.small time
  have cold : s.hot = false := by
    cases e : s.hot
    · rfl
    · have := h.cold time e; omega
  have ad := r.adder
  have gain := r.gain
  have face := r.facing
  have air := r.jump time
  have walk : p = .run → t.air = false ∧ m.val = 1 := by
    intro run
    have sel := r.run run
    split at sel <;> simp_all
    omega
  have brake : t.air = false → m.val = 0 → t.v ≤ s.v := by
    intro ground idle
    rcases r.friction with f | ⟨e,_⟩
    · have := f.brake (by omega) (by omega)
      have := r.size
      omega
    · simp [ground] at e
  have add : a = (if p = .run then 228 else 152) * (if s.face = 1 then 1 else 2) := by
    simpa [dir,cold,show ¬s.v < -8192 by omega,show ¬8448 ≤ s.v by omega] using ad
  have skid := r.skid
  cases e : t.air
  · have prev : s.face = 1 ∨ s.air = false := by
      cases b : s.air <;> simp_all
    by_cases right : t.face = 1
    · by_cases f : s.face = 1
      · simp [State.sample,right,f]
        simp [f] at add
        split at add <;> omega
      · have b := prev.resolve_left f
        simp [State.sample,right,f,b]
        have := r.size; omega
    · have noRun : p ≠ .run := by
        intro run
        simp [e,(walk run).2] at face
        omega
      rw [ite_eq_right noRun] at add
      have low : m.val = 0 ∨ 2816 ≤ s.v := by
        have diff : m.val ≠ s.moving := by
          simp [e] at face
          split at face <;> omega
        have := skid e
        omega
      by_cases f : s.face = 1
      · simp [State.sample,e,right,f]
        simp [e,f] at face
        simp [f] at add
        split at face <;> omega
      · have b := prev.resolve_left f
        simp [State.sample,e,right,f,b]
        simp [f] at add
        have := brake e
        omega
  · have keep : t.face = s.face := by simpa [e] using face
    have noRun : p ≠ .run := by intro run; have := (walk run).1; simp_all
    have clip : t.v ≤ 6399 := by
      rcases r.friction with f | ⟨_,_,same⟩
      · rcases r.pace with run | w
        · contradiction
        by_cases bit : m.val % 2 = 1
        · exact f.walk w bit
        · have := f.brake (by omega) (by omega); have := r.size; omega
      · omega
    by_cases right : s.face = 1
    · simp [State.sample,keep,right]
      simp [noRun,right] at add; omega
    · cases b : s.air <;> simp [State.sample,e,keep,right,b] <;>
        simp [noRun,right] at add <;> omega

theorem Rule.late (r : Rule k s t m u a p) : Dash.late s.sample t.sample := by
  by_cases low : t.v ≤ 6399
  · exact .inl low
  right
  have := r.reset
  have gain := r.gain
  have size := r.size
  have pos : 256 ≤ s.v := by omega
  have dir := r.direction pos
  have face := r.facing
  have ad := r.adder
  have add : a = 228 ∨ a = 152 ∨ a = 208 ∨ s.face ≠ 1 := by
    by_cases f : s.face = 1
    · simp [f,dir] at ad
      split at ad <;> repeat' split at ad
      all_goals omega
    · exact .inr (.inr (.inr f))
  have other : t.face ≠ 1 → t.v ≤ s.v - 152 ∨ (s.face ≠ 1 ∧ 6400 ≤ s.v) := by
    intro f
    rcases r.friction with change | ⟨air,_,eq⟩
    · by_cases bit : m.val % 2 = 1
      · rcases r.pace with run | walk
        · have sel := r.run run
          split at sel
          · rename_i air
            simp [air] at face
            omega
          · rename_i ground
            simp [ground,sel,dir] at face
            omega
        · exact False.elim (low (change.walk walk bit))
      · have := change.brake (by omega) (by omega)
        omega
    · simp [air] at face
      omega
  have switch : s.face ≠ 1 → t.face ≠ 1 → 6400 ≤ s.v := by
    intro away f
    have := other f
    omega
  by_cases sf : s.face = 1
  · by_cases tf : t.face = 1
    · simp [State.sample,sf,tf]; omega
    · have := other tf
      cases b : t.air <;> simp [State.sample,sf,tf,b] <;> omega
  · by_cases tf : t.face = 1
    · cases b : s.air <;> simp [State.sample,sf,tf,b] <;> omega
    · have high := switch sf tf
      cases b : s.air <;> simp [State.sample,sf,b,high] <;> omega

theorem advance (r : Rule k s t m u a p) (h : Valid k s) (short : k < 32) :
    Valid (k+1) t ∧ Dash.Step k s.sample t.sample := by
  have := r.reset
  have size := r.size
  have bounds := r.gain
  have cap : t.v ≤ 10495 := by
    have := r.bounds
    have := h.cap
    omega
  have update : Dash.update k s.sample t.sample := by
    unfold Dash.update
    split
    · subst k; exact (r.start h).1
    split
    · exact r.early h (by omega)
    split
    · exact r.late
    · simp only [State.sample]; omega
  have upper := update_ceiling k _ _ (h.upper short) update
  have pos := r.position
  refine ⟨⟨by omega,cap,?_,?_,?_,?_⟩, by
    simp only [Step,State.sample] at update ⊢
    exact ⟨by omega,fun _ => ⟨update,pos⟩⟩⟩
  · intro first
    have : k = 0 := by omega
    subst k
    exact (r.start h).2
  · have := h.negative; omega
  · intro early hot
    have := h.negative
    have := h.small (by omega)
    rcases r.heat hot with old | left | right
    · have := h.cold (by omega) old; omega
    · omega
    · omega
  · exact fun _ => upper

end Speedrun.World11.Accel

#print axioms Speedrun.World11.Accel.advance
