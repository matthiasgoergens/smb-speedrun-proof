import Speedrun.PoleWindow
import Speedrun.RouteWitness

namespace Speedrun.World11.Castle

/-- QuickNES post-frame 1046 onwards, translated to the Dash origin.
The first 17 moves agree with the opening room. Only X matters after
tick 32. The staircase approach loses one sixteenth on tick 128. -/
def runUp (k : Nat) : Dash.Sample :=
  match k with
  | 18 => ⟨13344, 5168, .jump⟩
  | 19 => ⟨13680, 5472, .jump⟩
  | 20 => ⟨14032, 5776, .jump⟩
  | 21 => ⟨14400, 6080, .jump⟩
  | 22 => ⟨14784, 6384, .jump⟩
  | 23 => ⟨15200, 6840, .right⟩
  | 24 => ⟨15616, 6688, .jump⟩
  | 25 => ⟨16048, 7144, .jump⟩
  | 26 => ⟨16512, 7600, .jump⟩
  | 27 => ⟨17008, 8056, .jump⟩
  | 28 => ⟨17536, 8512, .jump⟩
  | 29 => ⟨18096, 8968, .jump⟩
  | 30 => ⟨18656, 8968, .jump⟩
  | 31 => ⟨19232, 9424, .jump⟩
  | 32 => ⟨19840, 9880, .jump⟩
  | _ => if k < 18 then Dash.witness k else
      ⟨19840 + 640 * ((k : Int) - 32) - (if k < 128 then 0 else 16), 0, .right⟩

set_option maxRecDepth 4096 in
private theorem runUp_ok :
    (List.range 233).all (fun k => decide (Dash.Step k (runUp k) (runUp (k+1)))) = true := by
  decide

private def before : Descent := ⟨⟨⟨-528,10320⟩,40,false,false⟩,161⟩
private def contact₁ : Descent := ⟨⟨⟨-144,80⟩,40,false,false⟩,165⟩
private def contact₂ : Descent := ⟨⟨⟨96,108⟩,1,true,true⟩,169⟩
private def contact₃ : Descent := ⟨⟨⟨352,108⟩,1,true,true⟩,173⟩
private def floorState : Fall := ⟨⟨128,12⟩,2,false,false⟩
def grabHistory : History := ⟨2,1,true,80⟩

private theorem final_jump : Window.JumpGrab floorState grabHistory 3 := by
  let y : Nat → Int := fun i => [45056,44032,43040,42160][i]?.getD 0
  let v : Nat → Int := fun i => [-1024,-992,-880,-768][i]?.getD 0
  let path : Nat → Hop := fun i =>
    if i = 0 then floorState.toHop else if i = 1 then ⟨112,-196⟩ else ⟨96,-196⟩
  refine ⟨y,v,3158,164,-196,path,?_,?_,by decide,rfl,?_,?_,by decide,?_,?_,?_⟩
  · refine ⟨?_,?_,?_,?_,?_⟩
    all_goals dsimp only [y,v]
    all_goals first | decide | (intro i hi; have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
                                rcases this with rfl | rfl | rfl <;> decide)
  · unfold y v Window.contact
    decide
  · intro i hi _
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> exact ⟨-196, by unfold path; decide⟩
  all_goals unfold path
  all_goals decide

theorem return_reference : ReturnRoom 240 grabHistory := by
  refine ⟨233, 3, 0, 3, before, contact₃, floorState, floorState, 2, ?_, by decide,
    ?_, by decide, .zero _, ?_, by decide⟩
  · refine ⟨runUp, by decide, by decide, ?_, by decide⟩
    intro k hk
    exact of_decide_eq_true (List.all_eq_true.mp runUp_ok k (List.mem_range.mpr hk))
  · have a : Descend before contact₁ := ⟨by decide, by decide, by decide, 40, by decide⟩
    have b : Descend contact₁ contact₂ := ⟨by decide, by decide, by decide, -1, by decide⟩
    have c : Descend contact₂ contact₃ := ⟨by decide, by decide, by decide, 0, by decide⟩
    exact .tick (.tick (.tick (.zero _) a) b) c
  · exact Window.timed final_jump

def ModelledPipe (load : Nat) : Prop :=
  ∃ first bonus last walk h,
    Route.PipeRoute first bonus last walk load ∧ 111 ≤ bonus ∧
    ReturnRoom last h ∧ h.atDoor walk

theorem modelled_pipe_optimal :
    ModelledPipe 1942 ∧ ∀ load, ModelledPipe load → 1942 ≤ load := by
  constructor
  · exact ⟨368,111,240,126,grabHistory,Route.reference,by decide,return_reference,
      by unfold History.atDoor; decide +kernel⟩
  · rintro load ⟨_, _, _, _, _, route, bonus, room, door⟩
    exact pipe_no_improvement route bonus room door

end Speedrun.World11.Castle

#print axioms Speedrun.World11.Castle.modelled_pipe_optimal
