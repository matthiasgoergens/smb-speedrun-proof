import Speedrun.FlagStages
import Speedrun.RouteWitness

namespace Speedrun.Warps
open World11 World11.Route World11.Castle

/-- Use a checked standing start, then coast at the running cap.
This is a witness in the relaxation, independent of the replay. -/
private def fast (k : Nat) : Dash.Sample :=
  if k ≤ 32 then Dash.witness k
  else ⟨19984 + 640 * ((k : Int) - 32),0,.right⟩

private theorem fast_step (k : Nat) : Dash.Step k (fast k) (fast (k+1)) := by
  by_cases h : k < 32
  · rw [fast,fast,ite_eq_left (by omega),ite_eq_left (by omega)]
    exact Dash.witness_steps k (by omega)
  by_cases eq : k = 32
  · subst k
    decide
  simp [Dash.Step,fast,show ¬ k ≤ 32 by omega,show ¬ k+1 ≤ 32 by omega,h]
  omega

private theorem surface {pole : Nat} (pos : (pole : Int)*256 ≤ (fast n).x) : Surface pole n :=
  ⟨fast, by decide, by decide, fun k _ => fast_step k,pos⟩

private theorem walk : Door 126 :=
  .inl ⟨⟨2,1,true,80⟩,by unfold History.atDoor; decide +kernel⟩

theorem four_one_optimal :
    SmallCastle 3584 3000 401 2061 ∧
    ∀ elapsed, SmallCastle 3584 3000 401 elapsed → 2061 ≤ elapsed :=
  ⟨⟨126,walk,.inl ⟨1443,surface (by decide),1942,0,by decide,prompt 1942⟩⟩,
    fun _ => four_one⟩

theorem eight_one_optimal :
    SmallCastle 6000 5700 301 2880 ∧
    ∀ elapsed, SmallCastle 6000 5700 301 elapsed → 2880 ≤ elapsed :=
  ⟨⟨126,walk,.inl ⟨2411,surface (by decide),2770,0,by decide,prompt 2770⟩⟩,
    fun _ => eight_one⟩

end Speedrun.Warps
#print axioms Speedrun.Warps.four_one_optimal
#print axioms Speedrun.Warps.eight_one_optimal
