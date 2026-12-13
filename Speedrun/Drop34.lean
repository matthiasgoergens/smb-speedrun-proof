import Speedrun.AccelModel
import Speedrun.Offsets

namespace Speedrun.Warps.Drop
open World11.Accel

/-- The first 50 horizontal calls use the unobstructed frame model.
Air movement includes the landing update. -/
structure Opening (x : Nat → Int) (s : Nat → Frame) : Prop where
  rest : (s 0).velocity.units = 0
  dir : (s 0).moving = 0
  face : (s 0).face = 1
  cold : (s 0).running = 0
  pos : ∀ i ≤ 50, (s i).x = x i
  steps : ∀ i < 50, ∃ pad : Input, (s i).Ready ∧ (s i).next pad = s (i+1) ∧
    (i < 34 → pad.air = true)

/-- Negative speeds can use a running adder, but even the largest
such adder cannot make the next speed exceed 456. Below one pixel
per sixteen ticks, the walking adder may be doubled. -/
private theorem airStep (r : Rule k s t m u a p) (air : t.air = true)
    (face : s.face = 1) (cold : s.hot = false) (bound : s.v < 6400) :
    t.v ≤ 456 ∨ (0 < s.v ∧ s.v < 256 ∧ t.v ≤ 559) ∨ (256 ≤ s.v ∧ t.v ≤ s.v + 152) := by
  have gain := r.gain
  have reset := r.reset
  have size := r.size
  by_cases positive : 0 < s.v
  · have walk : p ≠ .run := by
      intro run
      have := r.run run
      simp only [air,↓reduceIte] at this
      omega
    have ad := r.adder
    simp only [walk,cold,face,show ¬s.v < -8192 by omega,show ¬8448 ≤ s.v by omega,
      Bool.false_eq_true,false_or,↓reduceIte] at ad
    by_cases fast : 256 ≤ s.v
    · simp [r.direction fast] at ad
      omega
    · split at ad <;> omega
  · omega

private theorem Opening.state (o : Opening x s) (hi : i ≤ 34) :
    (s i).velocity.units ≤ 152 + 152*(i : Int) ∧ (s i).face = 1 ∧ (s i).running = 0 ∧
    (i = 1 → 0 < (s i).velocity.units → 256 ≤ (s i).velocity.units) := by
  induction i with
  | zero => simp [o.rest,o.face,o.cold]
  | succ i ih =>
    obtain ⟨prev,face,cold,first⟩ := ih (by omega)
    obtain ⟨pad,ready,eq,h⟩ := o.steps i (by omega)
    have air := h (by omega)
    have rule := (s i).rule pad i ready (fun _ _ _ ↦ air)
    rw [eq] at rule
    have nextAir : (s (i+1)).air = true := by rw [← eq]; exact air
    have nextFace : (s (i+1)).face = 1 := by simp [← eq,Frame.next,air,face]
    have nextCold : (s (i+1)).running = 0 := by
      simp [← eq,Frame.next,Frame.nextRunning,air,cold]
    by_cases zero : i = 0
    · subst i
      have valid : Valid 0 (s 0).project := by
        constructor <;> simp [Frame.project,o.rest,o.dir,o.face,o.cold,World11.Dash.ceiling]
      obtain ⟨speed,firstMove⟩ := rule.start valid
      exact ⟨speed,nextFace,nextCold,fun _ ↦ firstMove⟩
    · have gain := airStep rule nextAir face (by simp [Frame.project,cold]) (by
        simp only [Frame.project]
        omega)
      simp only [Frame.project] at gain
      exact ⟨by omega,nextFace,nextCold,by omega⟩

theorem Opening.fall (o : Opening x s) :
    Offsets.Window x 0 34 Offsets.drop ∧ (s 34).velocity.units ≤ 5320 ∧
    (s 34).face = 1 ∧ (s 34).running = 0 := by
  obtain ⟨bound,face,cold,_⟩ := o.state (i := 34) (by decide)
  refine ⟨?_,bound,face,cold⟩
  intro i hi
  obtain ⟨pad,_,eq,_⟩ := o.steps i (by omega)
  have gain := (o.state (i := i+1) hi).1
  rw [Nat.zero_add,← o.pos (i+1) (by omega),← o.pos i (by omega),← eq]
  rw [← eq] at gain
  simp only [Frame.next,Offsets.drop] at gain ⊢
  omega

end Speedrun.Warps.Drop
#print axioms Speedrun.Warps.Drop.Opening.fall
