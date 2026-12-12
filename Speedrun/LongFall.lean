import Speedrun.Return

namespace Speedrun.World11.Castle

/-- High recorded speed can survive several pushes only if none
of them switches direction. There is no bound here on the number
of contacts or on the vertical velocity. -/
theorem stale_speed (feet : Runs Foot k start finish)
    (outside : start.x < -512) (fast : 25 ≤ finish.absolute)
    (deep : -512 ≤ finish.x) : finish.left = false ∧ finish.x ≤ -129 := by
  induction feet with
  | zero => omega
  | @tick _ _ s t _ edge ih =>
    rcases edge with far | ⟨⟨_,_,_,push⟩,after⟩
    · omega
    by_cases near : -512 ≤ s.x
    · obtain ⟨wall,stale⟩ := after near
      obtain ⟨old,dir⟩ := stale fast
      obtain ⟨left,bound⟩ := ih outside old near
      exact ⟨dir.trans left, by have := wall (dir.trans left); omega⟩
    · cases h : t.left <;> simp [h] at push ⊢ <;> omega

def CannotSprint (s : Fall) : Prop :=
  (s.x < -768 ∨ s.v ≤ 255) ∧ (25 ≤ s.absolute → s.x < 0)

theorem after_floor (step : Floor s t) (speed : 25 ≤ s.absolute → s.x < 0) :
    CannotSprint t := by
  unfold CannotSprint
  rcases step with far | ⟨stop,cap,near⟩
  · omega
  refine ⟨.inr stop,fun fast => ?_⟩
  by_cases deep : -512 ≤ s.x
  · obtain ⟨push,stale⟩ := near deep
    omega
  · omega

theorem any_landing (feet : Runs Foot k start finish)
    (outside : start.x < -512) (land : Floor finish a)
    (waits : Runs Floor delay a b) : CannotSprint b := by
  induction waits with
  | zero =>
    apply after_floor land
    intro fast
    by_cases deep : -512 ≤ finish.x
    · have := stale_speed feet outside fast deep
      omega
    · omega
  | tick _ step ih => exact after_floor step (ih land).2

theorem any_rise (init : CannotSprint s) (grab : TimedRise s h rise) :
    rise = 3 ∧ 0 ≤ s.x ∧ (h.fastWalk → 192 ≤ s.x) := by
  rcases grab with ⟨_,fast,b,one,two⟩ | ⟨rfl,b,c,one,two,three⟩
  · have := fast_hop_depth _ _ _ one two
    unfold CannotSprint at init
    omega
  refine ⟨rfl,slow_hop_depth _ _ _ _ init.1 one two three,fun fast => ?_⟩
  apply Int.le_of_not_gt
  intro small
  exact slow_hop _ _ _ _ (by omega) init.1 one two three fast

/-- Limit the speed of unconstrained steps outside the foot column.
The earlier Foot relation alone imposes no limit on these steps. -/
def CappedFoot (s t : Fall) : Prop := Foot s t ∧ t.x ≤ s.x + 640

private theorem forget (run : Runs CappedFoot k s t) : Runs Foot k s t := by
  induction run with
  | zero => exact .zero _
  | tick _ step ih => exact .tick ih step.1

/-- Discard any checks before tick 234. The last such check starts
no farther right than X = 3154.1875, so even the largest effective
push cannot put Mario inside the foot column. -/
private theorem suffix (run : Runs CappedFoot k start finish)
    (outside : start.x < -512)
    (pos : start.x ≤ -976 + 640*((n : Int)-232)) :
    ∃ m s, Runs Foot m s finish ∧ s.x < -512 ∧ (m = 0 ∨ 233+m ≤ n+k) := by
  induction k generalizing n start with
  | zero => exact ⟨0,start,forget run,outside,.inl rfl⟩
  | succ k ih =>
    by_cases late : 233 ≤ n
    · exact ⟨k+1,start,forget run,outside,.inr (by omega)⟩
    obtain ⟨t,⟨foot,cap⟩,tail⟩ := run.uncons
    have far : t.x < -512 := by
      rcases foot with far | ⟨⟨_,_,_,push⟩,_⟩
      · exact far
      split at push <;> omega
    obtain ⟨m,s,rest,init,time⟩ := ih (n := n+1) tail far (by omega)
    exact ⟨m,s,rest,init,by omega⟩

/-- Even without a bound on vertical speed, improving 1-1 requires
a landing on tick 238 followed by a jump on the very next tick. -/
theorem long_fall_deadline (route : Route.PipeRoute first bonus last walk load)
    (underground : 111 ≤ bonus) (earlier : load < 1942)
    (ordinary : h.atDoor walk) (approach : Approach n start.x) (late : 32 ≤ n)
    (outside : start.x < -512) (feet : Runs CappedFoot k start finish)
    (land : Floor finish a) (waits : Runs Floor delay a b)
    (grab : TimedRise b h rise) (clock : n+k+1+delay+rise ≤ last) :
    first = 368 ∧ bonus = 111 ∧ last = 241 ∧ walk = 125 ∧
    n+k = 237 ∧ 4 ≤ k ∧ delay = 0 ∧ rise = 3 ∧ 192 ≤ b.x := by
  have launch := any_landing (forget feet) outside land waits
  obtain ⟨three,depth,fast⟩ := any_rise launch grab
  have pos : start.x ≤ -976 + 640*((n : Int)-232) := by
    obtain ⟨path,x,v,steps,eq⟩ := approach
    have := (Dash.bound path n x v steps).1
    have tail := Dash.tail (n-32)
    rw [show 32 + (n-32) = n by omega] at tail
    omega
  obtain ⟨m,s,rest,far,time⟩ := suffix feet outside pos
  have many : 3 ≤ m := by
    apply Nat.le_of_not_gt
    intro few
    have lim := foot_limit rest far (by omega)
    have := shallow_wait waits (shallow_landing lim (by omega) land)
    omega
  rcases improvement_cases h route earlier underground ordinary with early | high
  · omega
  have deep := fast high.2.2.2.2
  have four : 4 ≤ m := by
    apply Nat.le_of_not_gt
    intro few
    have := (wait_on_floor waits (landing rest far (by omega) land)).1
    omega
  have length : 4 ≤ k := by
    apply Nat.le_of_not_gt
    intro few
    have := (wait_on_floor waits (landing (forget feet) outside (by omega) land)).1
    omega
  omega

end Speedrun.World11.Castle

#print axioms Speedrun.World11.Castle.long_fall_deadline
