import Speedrun.BonusSprint
import Speedrun.BonusDetour
import Speedrun.ReturnWitness
import Speedrun.Slide
import Speedrun.VerticalRoute

namespace Speedrun.World11.Bonus

open NES

/-- QuickNES bonus movement ticks 34 to 51. Right until tick 48,
then no friction. The initial velocity is measured at first landing. -/
def ascentVelocity (i : Nat) : Velocity :=
  let v := 4256 + 152 * min i 14
  ⟨⟨v / 256, by omega⟩, ⟨v % 256, by omega⟩⟩

def ascentX : Nat → Int
  | 0 => 9568
  | i+1 => ascentX i + 16 * signedByte (ascentVelocity (i+1)).speed

def ascentSample (i : Nat) : Air :=
  let v := ascentVelocity i
  ⟨ascentX i, v, (signedByte v.speed).natAbs⟩

private theorem ascentReference : Ascent 34 (ascentSample 17) := by
  refine ⟨⟨34, by decide, by decide⟩, true, 10, ascentSample,
    by decide, by decide, ?_, rfl, ?_, ?_⟩
  · unfold Air.low; decide
  · intro i hi _
    let step := fun i => if i < 14 then
        (ascentVelocity i).friction (physics false .walk false false false) 1
      else ascentVelocity i
    have table : (List.range 17).all (fun j =>
        decide ((ascentSample j).absolute < 25 ∧
          (step j).speed = (ascentVelocity (j+1)).speed ∧
          (step j).force = (ascentVelocity (j+1)).force)) = true := by
      unfold step
      decide +kernel
    obtain ⟨low, speed, force⟩ :=
      of_decide_eq_true (List.all_eq_true.mp table i (List.mem_range.mpr hi))
    have eq : step i = ascentVelocity (i+1) := by
      cases a : step i
      cases b : ascentVelocity (i+1)
      simp [a,b] at speed force
      simp [speed,force]
    refine ⟨ascentVelocity (i+1), ?_, .inl rfl, ?_⟩
    · dsimp only [step] at eq
      split at eq
      · exact .inr ⟨false,false,1, by rw [ite_eq_right (Nat.not_le.mpr low)]; exact eq.symm, rfl⟩
      · exact .inl ⟨eq.symm, by simp [ascentSample,eq]⟩
    · simp only [ascentSample, ascentX]
      omega
  · exact fun _ _ => .inl (by decide)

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
  refine platform_of_ascent (n := 48) ascentReference traverse (by decide)
    (by decide) ?_ (by decide) (by decide)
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
  | slide (first bonus last walk : Nat)
      (route : Route.PipeRoute first bonus last walk load)
      (underground : Bonus.Exit bonus)
      (high : Castle.Slide.HighGrab last walk)
  | tail (first bonus last walk : Nat) (h : Castle.History)
      (route : Route.PipeRoute first bonus last walk load)
      (underground : Bonus.Exit bonus)
      (room : Castle.TailRoom last h)
      (door : h.atDoor walk)
  | behind (first bonus last walk : Nat) (h : Castle.History)
      (route : Route.PipeRoute first bonus last walk load)
      (underground : Bonus.Exit bonus)
      (lost : Castle.LateArrival last)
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
    | slide _ _ _ _ timing underground high =>
      exact Castle.Slide.no_improvement timing (Bonus.exit_time underground) high
    | tail _ _ _ _ _ timing underground room door =>
      exact Castle.tail_no_improvement timing (Bonus.exit_time underground) room door
    | behind _ _ _ _ _ timing underground lost door =>
      exact Castle.behind_no_improvement timing (Bonus.exit_time underground) lost door

end Speedrun.World11

#print axioms Speedrun.World11.normal_optimal
