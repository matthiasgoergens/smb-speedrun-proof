import Speedrun.FlagWitness

namespace Speedrun.Warps.Hammer
open World11 World11.Castle World11.Route

/-- On a low grab, the solid base stops positive whole-pixel
velocity at the wall. Translate the 1-1 pole model by 256 pixels. -/
def Low (n : Nat) (h : History) :=
  ∃ k, ∃ (a b : Castle.Hop),
    (∃ path : Nat → Dash.Sample, (path 0).x ≤ 10240 ∧ (path 0).v ≤ 0 ∧
      (∀ i < k, Dash.Step i (path i) (path (i+1))) ∧ a.x = (path k).x - 3414*256) ∧
    (a.x < -768 ∨ a.v ≤ 255) ∧ BaseStep a b ∧
    ((n = k+2 ∧ GrabStep b h) ∨
      (n = k+3 ∧ ∃ c, BaseStep b c ∧ GrabStep c h))

theorem low_time (run : Low n h) : 1369 ≤ n := by
  obtain ⟨k,a,b,⟨path,start,rest,steps,pos⟩,stop,one,tail⟩ := run
  have deep : 0 ≤ a.x ∧ k+2 ≤ n := by
    rcases tail with ⟨eq,last⟩ | ⟨eq,c,two,last⟩
    · have := fast_hop_depth a b h one last
      omega
    · exact ⟨slow_hop_depth a b c h stop one two last,by omega⟩
  have pathBound : Surface 3414 k := ⟨path,start,rest,steps,by omega⟩
  have := surface_bound pathBound (by decide)
  omega

/-- The large castle adds 32 pixels to the ordinary door distance. -/
def LongWalk (h : History) (t : Nat) :=
  120*256 ≤ h.fraction.val + h.profile.distance (t-48)

theorem long_time (walk : LongWalk h t) : 146 ≤ t := by
  have cap (p : Profile) : p.distance 97 < 119*256 + 1 := by
    rcases p with ⟨l,f,g⟩
    cases l <;> cases f <;> cases g <;> decide +kernel
  apply Nat.le_of_not_gt
  intro early
  have := h.profile.monotone (show t-48 ≤ 97 by omega)
  have := cap h.profile
  unfold LongWalk at walk
  omega

/-- On a high grab use the 61-tick slide bound, then charge only
one side-change wait and a walk at full walking speed. -/
def High (n walk : Nat) :=
  Surface 3414 n ∧ ∃ y dummy ticks finish k,
    y < 162*256 ∧ dummy < 256 ∧
    Runs Slide.Tick ticks (Slide.grab y dummy) finish ∧ finish.released = true ∧
    Travel 384 119 k ∧ ticks + 25 + k ≤ walk

/-- At 243 on the ordinary uninterrupted display clock, require just
ten extra ticks between successive fireworks. -/
def End (n walk : Nat) :=
  High n walk ∨ ∃ h t, Low n h ∧ LongWalk h t ∧
    t + (if 301 - drops n = 243 then 2*10 else 0) ≤ walk

theorem no_improvement (run : End n walk) (clock : Finish 301 n walk elapsed) :
    1935 ≤ elapsed := by
  obtain ⟨bus,phase,time,cost⟩ := finish_grid clock
  unfold drops at cost
  rcases run with ⟨path,_,_,_,_,_,high,byte,slide,done,stride,budget⟩ | ⟨h,t,low,walked,seq⟩
  · have := surface_bound path (by decide)
    have := Slide.slide_time slide high byte done
    have := travel_bound stride
    omega
  · have := low_time low
    have := long_time walked
    unfold drops at seq
    split at seq <;> omega

end Speedrun.Warps.Hammer
#print axioms Speedrun.Warps.Hammer.no_improvement

namespace Speedrun.Warps.Hammer
open World11 World11.Castle World11.Route

private theorem repeat_slide (s : Slide.State) (k : Nat) :
    Runs Slide.Tick k s (Nat.repeat Slide.step k s) := by
  induction k with
  | zero => exact .zero _
  | succ k ih => exact .tick ih (.inr rfl)

theorem reference : End 1367 173 :=
  .inl ⟨surface (by decide),17*256+64,110,61,_,87,by decide,by decide,
    repeat_slide _ _,by decide +kernel,cruise (by decide),by decide⟩

/-- Maru's last three low-grab updates. Positions are relative
to X = 3414. The relaxed prefix needs only to reach the launch. -/
private def approach (i : Nat) : Dash.Sample :=
  if i = 1390 then ⟨3414*256+16,136,.right⟩ else fast i

private theorem approach_step (k : Nat) (hk : k < 1390) :
    Dash.Step k (approach k) (approach (k+1)) := by
  by_cases last : k = 1389
  · subst k
    decide
  rw [approach,approach,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact fast_step k

theorem low_reference : End 1393 147 ∧ Finish 301 1393 147 1935 := by
  let h : History := ⟨1,1,true,0⟩
  refine ⟨.inr ⟨h,147,?_,by unfold LongWalk h; decide +kernel,by decide⟩,
    1815,0,by decide,prompt 1815⟩
  refine ⟨1390,⟨16,136⟩,⟨0,-72⟩,⟨approach,by decide,by decide,approach_step,rfl⟩,
    .inr (by decide),⟨-72,by decide⟩,.inr ⟨rfl,⟨-16,-72⟩,
      ⟨-72,by decide⟩,⟨384,?_⟩⟩⟩
  unfold h
  decide

theorem optimal : (∃ n walk, End n walk ∧ Finish 301 n walk 1935) ∧
    ∀ n walk elapsed, End n walk → Finish 301 n walk elapsed → 1935 ≤ elapsed :=
  ⟨⟨1367,173,reference,1817,0,by decide,prompt 1817⟩,fun _ _ _ => no_improvement⟩

end Speedrun.Warps.Hammer
#print axioms Speedrun.Warps.Hammer.optimal

#print axioms Speedrun.Warps.Hammer.low_reference
