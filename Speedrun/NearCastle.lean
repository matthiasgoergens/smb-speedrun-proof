import Speedrun.CastlePath

namespace Speedrun.Warps.CastlePath
open Room CastleRuns

/-- The pool is unavoidable even with forty-one spare ticks.
Only the two intermediate land rooms may be omitted. -/
def Options (r : Room) (rooms : List Room) (ticks : Nat) :=
  rooms = itinerary r ∨
  (r = start ∧ rooms = [start,pool,final] ∧ 2645 ≤ ticks) ∨
  (r = start ∧ rooms = [start,turn,pool,final] ∧ 2647 ≤ ticks) ∨
  (r = start ∧ rooms = [start,raised,pool,final] ∧ 2647 ≤ ticks) ∨
  (r = raised ∧ rooms = [raised,pool,final] ∧ 1953 ≤ ticks)

theorem near (j : Journey r ticks rooms) (fresh : r ≠ retry)
    (fast : ticks < remaining r + 42) : Options r rooms ticks := by
  induction j with
  | axe landRoom limit marker run =>
    rename_i r _ _
    cases r <;> simp [Options,itinerary,Fence] at limit landRoom ⊢ <;> omega
  | pipe limit dest work rest clock ih =>
    have debt := charge dest limit work
    have tail := lower rest
    unfold penalty at debt
    split at debt
    · rename_i forward
      rename_i r _ s _ _ _ _
      have nextRoom : s ≠ retry := by
        rintro rfl
        cases r <;> simp [next] at forward
      have sub := ih nextRoom (by omega)
      cases r <;> simp [next] at forward <;> subst s
      all_goals simp [Options,itinerary,remaining,transfer] at sub debt clock ⊢
      all_goals first | contradiction | grind
    · omega
  | skip dest b rest clock ih =>
    have debt := bypass_margin dest b
    have tail := lower rest
    have sub := ih (by cases b <;> decide) (by split at debt <;> omega)
    cases b <;> simp [Options,itinerary,remaining,transfer] at sub debt tail clock fresh ⊢
    all_goals grind

private theorem poolRoute : Journey pool 1148 [pool,final] := by
  have last : Journey final 278 [final] :=
    .axe (edge := 4588) (by decide) (by simp) (by decide) (fun _ => axe_ref)
  exact .pipe (s := final) (n := 696) (edge := 896) trivial
    ⟨1056,by decide,by decide⟩ Swim.optimal.1 last (by decide)

private theorem longRun : Run 635 ((3393-1848)*256) := by
  let p := fun i : Nat ↦ if i ≤ 32 then World11.Dash.witness i else
    (⟨19984 + 640*((i : Int)-32),0,.right⟩ : World11.Dash.Sample)
  refine ⟨by decide,p,by decide,by decide,?_,by decide⟩
  intro i hi
  by_cases early : i < 32
  · simp only [p,ite_eq_left (show i ≤ 32 by omega),ite_eq_left (show i+1 ≤ 32 by omega)]
    exact World11.Dash.witness_steps i (by omega)
  refine ⟨?_,fun h ↦ (early h).elim⟩
  by_cases eq : i = 32
  · subst i
    decide
  simp [p,show ¬ i ≤ 32 by omega,show ¬ i+1 ≤ 32 by omega]
  omega

theorem skipRaised : Journey start 2647 [start,turn,pool,final] := by
  have back : Journey turn 1513 [turn,pool,final] :=
    .pipe (s := pool) (n := 195) (edge := 3345) (by simp [Fence]) ⟨3648,by decide,by decide⟩
      (.inl turn_ref) poolRoute (by decide)
  have run : opening 2436 2436 964 :=
    ⟨58,cruise (by decide),by decide,952,0,cruise (by decide),cruise (by decide),by decide⟩
  exact .skip (s := turn) (n := 964) (edge := 2241) ⟨2544,by decide,by decide⟩
    (.first (peak := 2436) (pipe := 2436) (by decide) (by unfold highPipe; decide) run) back (by decide)

theorem skipTurn : Journey start 2647 [start,raised,pool,final] := by
  have high : Journey raised 1953 [raised,pool,final] :=
    .skip (s := pool) (n := 635) (edge := 3345) ⟨3648,by decide,by decide⟩
      (.second (peak := 3393) (by decide) longRun) poolRoute (by decide)
  exact .pipe (s := raised) (n := 524) (edge := 1170) (by simp [Fence]) ⟨1328,by decide,by decide⟩
    loop_ref high (by decide)

end Speedrun.Warps.CastlePath
#print axioms Speedrun.Warps.CastlePath.skipRaised
#print axioms Speedrun.Warps.CastlePath.skipTurn
#print axioms Speedrun.Warps.CastlePath.near
