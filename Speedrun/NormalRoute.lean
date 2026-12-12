import Speedrun.BonusExits
import Speedrun.ReturnWitness

namespace Speedrun.World11.Bonus

/-- QuickNES bonus movement ticks 45 to 51. -/
def edgeX : Nat → Int
  | 0 => 13040
  | k+1 => 13408 + 384 * (k : Int)

/-- Ticks 51 to 99, ending at X = 173. After index ten only X
is needed. The last three updates slow down for pipe entry. -/
def traverse (k : Nat) : Dash.Sample :=
  match k with
  | 0 => ⟨15328,6384,.right⟩
  | 1 => ⟨15712,6384,.right⟩
  | 2 => ⟨16112,6612,.right⟩
  | 3 => ⟨16512,6460,.other⟩
  | 4 => ⟨16944,6916,.jump⟩
  | 5 => ⟨17392,7372,.jump⟩
  | 6 => ⟨17872,7828,.jump⟩
  | 7 => ⟨18384,8284,.jump⟩
  | 8 => ⟨18928,8740,.jump⟩
  | 9 => ⟨19488,9196,.jump⟩
  | 10 => ⟨20080,9652,.jump⟩
  | 46 => ⟨43088,0,.right⟩
  | 47 => ⟨43696,0,.right⟩
  | 48 => ⟨44288,0,.right⟩
  | _ => ⟨20704 + 640 * ((k : Int) - 11),0,.right⟩

theorem reference : Room 111 := by
  refine ⟨78, 1, 33, by decide, by decide, ?_, by decide, by decide⟩
  refine ⟨45, 48, edgeX, traverse, by decide, by decide, ?_, by decide, by decide,
    ?_, by decide, by decide⟩
  · have ok : (List.range 6).all
        (fun i => decide (edgeX (i+1) ≤ edgeX i + 24*16)) = true := by decide
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
  · have ok : (List.range 48).all
        (fun i => decide (Dash.Step (22+i) (traverse i) (traverse (i+1)))) = true := by decide
    exact fun i hi => of_decide_eq_true (List.all_eq_true.mp ok i (List.mem_range.mpr hi))

end Speedrun.World11.Bonus

namespace Speedrun.World11

/-- Sufficient conditions for the surface and pipe arguments. No
claim that these two cases exhaust cartridge executions. -/
inductive NormalRoute (load : Nat) : Prop where
  | surface (path : Nat → Dash.Sample) (n spent active stalls : Nat)
      (start : (path 0).x ≤ 10240) (rest : (path 0).v ≤ 0)
      (steps : ∀ k < n, Dash.Step k (path k) (path (k+1)))
      (approach : 3152 * 256 ≤ (path n).x)
      (timer : Route.Room n spent)
      (sequence : n + (401 - spent) + 33 ≤ active)
      (exit : Route.Exit active stalls load)
  | pipe (first bonus last walk : Nat) (h : Castle.History)
      (route : Route.PipeRoute first bonus last walk load)
      (underground : Bonus.Exit bonus)
      (room : Castle.ReturnRoom last h)
      (door : h.atDoor walk)

theorem normal_optimal : NormalRoute 1942 ∧ ∀ load, NormalRoute load → 1942 ≤ load := by
  constructor
  · exact .pipe 368 111 240 126 Castle.grabHistory Route.reference (.fast Bonus.reference)
      Castle.return_reference (by unfold Castle.History.atDoor; decide +kernel)
  · intro load route
    cases route with
    | surface path _ _ _ _ start rest steps approach timer seq exit =>
      exact Route.surface_no_improvement path start rest steps approach timer seq exit
    | pipe _ _ _ _ _ timing underground room door =>
      exact Castle.pipe_no_improvement timing (Bonus.exit_time underground) room door

end Speedrun.World11

#print axioms Speedrun.World11.normal_optimal
