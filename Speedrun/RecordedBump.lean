import Speedrun.NineDrift

namespace Speedrun.Warps.FreezeSearch
open Offsets

theorem SeriesWith.mapDrift (path : SeriesWith x p t lead count)
    (f : ∀ a b, p a b → q a b) : SeriesWith x q t lead count := by
  induction path with
  | start => exact .start
  | run _ h k ih => exact .run ih h k
  | bump _ hit drift duration camera trace ih =>
    exact .bump ih hit (f _ _ drift) duration camera trace

theorem RoomWith.mapDrift (room : RoomWith x p n count)
    (f : ∀ a b, p a b → q a b) : RoomWith x q n count := by
  obtain ⟨lead,path,scroll⟩ := room.series
  exact ⟨room.start,room.opening,room.cap,room.room,
    ⟨lead,path.mapDrift f,scroll⟩,room.brake,room.pipe⟩

/-- Extract the actual recorded impact and release. Running before
or after the contact cannot independently raise the camera lead. -/
theorem SeriesWith.sole (path : SeriesWith x p t lead count) :
    50 ≤ t ∧ (count = 0 → lead ≤ 112) ∧
    (count = 1 → 132 ≤ lead → ∃ a b v f, 50 ≤ a ∧ b+21 ≤ t ∧
      x (a+1)-x a ≤ 384 ∧ p a b ∧ a+2 ≤ b ∧
      lead ≤ 111 + x (b+15)/256 - x (a+1)/256 ∧ Recovery.Trace x b 21 v f) := by
  induction path with
  | start => exact ⟨by decide,fun _ ↦ by decide,by omega⟩
  | run _ later scroll ih =>
    refine ⟨by omega,fun h ↦ by have := ih.2.1 h; omega,?_⟩
    intro one high
    obtain ⟨a,b,v,f,start,finish,hit,check,time,camera,trace⟩ := ih.2.2 one (by omega)
    exact ⟨a,b,v,f,start,by omega,hit,check,time,by omega,trace⟩
  | @bump a u c b w v f _ hit check time camera trace ih =>
    refine ⟨by omega,by omega,?_⟩
    intro one high
    have := ih.2.1 (by omega)
    exact ⟨a,b,v,f,ih.1,by omega,hit,check,time,by omega,trace⟩

/-- Preserve an arbitrary predicate attached to the bump, so that
the coverage supplied by a replay need only mention its own event. -/
theorem RoomWith.recorded {p : Nat → Nat → Prop}
    (room : RoomWith x (fun a b ↦ MotionPrefix x a b ∧ p a b) n count)
    (opening : Drop.Opening x s) (early : n ≤ 576) :
    count = 1 ∧ Room x n count ∧ ∃ a b, 50 ≤ a ∧ b+21 ≤ n-6 ∧
      x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 ∧
      FourTwo.Contender x a b ∧ ¬ Protected x b ∧ MotionPrefix x a b ∧ p a b := by
  have projected := (room.mapDrift (q := MotionPrefix x) (fun _ _ h ↦ h.1)).projectMotion opening early
  have one := (earlierCamera projected early).1
  obtain ⟨lead,path,scroll⟩ := room.series
  have pipe := room.pipe
  obtain ⟨a,b,v,f,start,finish,hit,⟨motion,check⟩,time,camera,trace⟩ :=
    path.sole.2.2 one (by omega)
  have last := charge room.brake
  have := room.room
  rw [show deficit stop 6 = 1936 by decide,show n-6+6 = n by omega] at last
  have := room.start
  have pre := mono room.cap start (by omega)
  have post := mono room.cap finish (by omega)
  have low {z : Nat → World11.Accel.Frame} (o : Drop.Opening x z) : 8176 ≤ lost x a := by
    have := o.cost
    unfold lost at *
    omega
  have first := low opening
  have high : lost x (n-6) ≤ 21616 := by unfold lost at *; omega
  have cap : ∀ i < b, x (i+1) ≤ x i + 640 := fun i h ↦ room.cap i (by omega)
  have avg := (motion.budget cap time hit first (by omega) trace).2
  unfold Average at avg
  have rise : 21 ≤ x (b+15)/256 - x (a+1)/256 := by omega
  refine ⟨one,projected,a,b,start,finish,by omega,⟨?_,by omega,fun _ ↦ low,cap⟩,?_,motion,check⟩
  · have := thaw trace
    have h := charge (recovery_window trace (k := 21) (by decide) (by decide))
    rw [show deficit Recovery.limit 21 = 7104 by decide] at h
    unfold lost at *
    refine ⟨hit,avg,by omega,by omega,by omega,by omega,rise,by unfold lost; omega,v,f,trace,?_⟩
    intro slow
    have := delayed trace slow
    omega
  rintro ⟨edge,w,g,run⟩
  have price := (run.price hit avg rise).2
  have space : b+27 ≤ n-6 := by
    have tail := mono room.cap (a := b) (b := n) (by omega) (by omega)
    unfold lost at tail
    omega
  have := mono room.cap space (by omega)
  omega

end Speedrun.Warps.FreezeSearch
#print axioms Speedrun.Warps.FreezeSearch.RoomWith.recorded
