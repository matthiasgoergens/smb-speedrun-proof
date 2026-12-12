import Speedrun.RouteClock

namespace Speedrun.World11.Route

private def iterate (f : α → α) (start : α) : Nat → α
  | 0 => start
  | n+1 => iterate f (f start) n

private theorem iterate_runs (f : α → α) (start : α) (n : Nat)
    (edge : ∀ s, step s (f s)) :
    Runs step n start (iterate f start n) := by
  induction n generalizing start with
  | zero => exact .zero _
  | succ n ih =>
    have prepend {k : Nat} {t u : α} (r : Runs step k t u) (e : step start t) : Runs step (k+1) start u := by
      induction r with
      | zero => exact .tick (.zero _) e
      | tick _ last hyp => exact .tick (hyp e) last
    exact prepend (ih _) (edge _)

private theorem fullRoom (n : Nat) :
    Room n (iterate (fun s : Display => s.tick true) ⟨0,0⟩ n).spent := by
  exact ⟨_, iterate_runs _ _ _ (fun _ => ⟨true, rfl⟩), rfl⟩

private theorem running (n : Nat) :
    Runs Clock.next n ⟨0,1⟩ ⟨n, (22 - n % 21) % 21⟩ := by
  induction n with
  | zero => exact .zero _
  | succ n ih =>
    refine .tick ih (.inr ?_)
    simp only [Clock.mk.injEq, true_and]
    have a := Nat.mod_lt n (by decide : 0 < 21)
    have b := Nat.mod_lt (n+1) (by decide : 0 < 21)
    split <;> omega

/-- A witness in the timing abstraction. The two inactive ticks may be
moved to the end because they leave both clock fields unchanged. -/
private theorem reference_exit : Exit 1619 2 1942 := by
  refine ⟨20, 127, .tick (.tick (running 1619) (.inl rfl)) (.inl rfl), ?_, rfl⟩
  let f := fun s : NES.FlagExit => s.tick 20 true true true
  have loaded : iterate f (.waiting ⟨20,6⟩) 127 = .loaded := by unfold f; decide +kernel
  rw [← loaded]
  exact iterate_runs f _ _ (fun _ => ⟨true, true, true, rfl⟩)

theorem reference : PipeRoute 368 111 240 126 1942 := by
  refine ⟨Dash.pipe_optimal.1, ?_⟩
  refine ⟨_, _, _, 1619, 2, 90, 281, 1, 1, fullRoom 368, fullRoom 111, fullRoom 240,
    Transfer.descent, Transfer.side, ?_, by decide, reference_exit⟩
  decide +kernel

/-- Sensitivity check only. The timing abstraction admits a 21-frame
improvement if the final room takes 239 ticks with the same castle walk.
Physical realisability is deliberately left to the motion proof. -/
theorem one_tick_earlier : PipeRoute 368 111 239 126 1921 := by
  refine ⟨Dash.pipe_optimal.1, _, _, _, 1618, 2, 90, 281, 1, 1,
    fullRoom 368, fullRoom 111, fullRoom 239, Transfer.descent, Transfer.side,
    ?_, by decide, ?_⟩
  · decide +kernel
  · refine ⟨0, 107, .tick (.tick (running 1618) (.inl rfl)) (.inl rfl), ?_, rfl⟩
    let f := fun s : NES.FlagExit => s.tick 20 true true true
    have loaded : iterate f (.waiting ⟨0,6⟩) 107 = .loaded := by unfold f; decide +kernel
    rw [← loaded]
    exact iterate_runs f _ _ (fun _ => ⟨true, true, true, rfl⟩)

/-- A sufficient downstream search target. Room lengths and walk duration
may be correlated. Only the joint lower bound matters. -/
theorem pipe_optimal_of_suffix
    {feasible : Nat → Nat → Nat → Nat → Nat → Prop}
    (suffix : ∀ first bonus last walk load, PipeRoute first bonus last walk load →
      feasible first bonus last walk load → 462 ≤ cost bonus + cost last + walk)
    (existsRef : feasible 368 111 240 126 1942) :
    (PipeRoute 368 111 240 126 1942 ∧ feasible 368 111 240 126 1942) ∧
    ∀ first bonus last walk load, PipeRoute first bonus last walk load →
      feasible first bonus last walk load → 1942 ≤ load := by
  refine ⟨⟨reference, existsRef⟩, ?_⟩
  intro first bonus last walk load route possible
  by_cases earlier : load < 1942
  · have target := suffix _ _ _ _ _ route possible
    have budget := (earlier_budget route earlier).2
    omega
  · omega

end Speedrun.World11.Route

#print axioms Speedrun.World11.Route.reference
#print axioms Speedrun.World11.Route.one_tick_earlier
#print axioms Speedrun.World11.Route.pipe_optimal_of_suffix

namespace Speedrun.World11.Route

/-- The earliest exit when every update runs and the music is done. -/
theorem prompt (active : Nat) :
    Exit active 0 (194 + active + ((22 - active % 21) % 21 + 107)) := by
  let f := fun s : NES.FlagExit => s.tick 20 true true true
  have finish : ∀ i : Fin 21,
      iterate f (.waiting ⟨i.val,6⟩) (i.val+107) = .loaded := by
    unfold f
    decide +kernel
  let phase : Fin 21 := ⟨(22 - active % 21) % 21, Nat.mod_lt _ (by decide)⟩
  refine ⟨phase.val, phase.val+107, running active, ?_, rfl⟩
  rw [← finish phase]
  exact iterate_runs f _ _ (fun _ => ⟨true, true, true, rfl⟩)

end Speedrun.World11.Route
#print axioms Speedrun.World11.Route.prompt
