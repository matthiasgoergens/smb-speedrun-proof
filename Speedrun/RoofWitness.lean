import Speedrun.Roof
import Speedrun.DashWitness

namespace Speedrun.Warps.Roof
open World11

def opening (i : Nat) : Dash.Sample :=
  { Dash.witness i with x := (Dash.witness i).x - 4096 }

/-- QuickNES projection of the edited HappyLee run. Only the velocity
window from t−10 to t+37 is used, including the walking clamp at 387. -/
def vel (i : Nat) : Int :=
  if i ≤ 385 then 10476
  else if i = 386 then 10448
  else if i ≤ 416 then 2976 + 416*(395-(i : Int))
  else if i = 417 then -5920
  else if i = 418 then -6080
  else if i = 419 then -5984
  else if i ≤ 423 then -6144
  else if i = 424 then -6600
  else -6448 - 456*((i : Int)-425)

private def landing : Nat → Int
  | 0 => 240064
  | k+1 => landing k + 16 * (vel (424+k) / 256)

def pos (i : Nat) : Int :=
  if i ≤ 32 then (opening i).x
  else if i ≤ 386 then 640*(i : Int) - 4592
  else if i ≤ 395 then 244992 - ramp 2976 (395-i)
  else if i ≤ 423 then 244992 + retreat 2976 (i-395)
  else if i ≤ 432 then landing (i-423)
  else 235568 - 640*((i : Int)-432)

private theorem window {a b : Nat} {P : Nat → Prop}
    (ok : ∀ j : Fin (b-a), P (a+j.val)) (i : Nat) (lo : a ≤ i) (hi : i < b) :
    P i := by
  simpa [Nat.add_sub_of_le lo] using ok ⟨i-a,by omega⟩

set_option maxHeartbeats 2000000 in
theorem witness : Path pos vel 395 475 := by
  constructor
  · refine ⟨opening,by decide,by decide,rfl,?_⟩
    intro i hi
    obtain ⟨h,c⟩ := Dash.witness_steps i (by omega)
    exact ⟨by simp [opening]; omega,fun k => ⟨(c k).1,by
      have := (c k).2
      simp [opening]; omega⟩⟩
  · decide
  · intro i lo hi
    by_cases early : i < 386
    · by_cases eq : i = 32
      · subst i; decide
      simp only [pos,ite_eq_right (show ¬ i ≤ 32 by omega),ite_eq_right (show ¬ i+1 ≤ 32 by omega),
        ite_eq_left (show i ≤ 386 by omega),ite_eq_left (show i+1 ≤ 386 by omega)]
      omega
    · have check : ∀ j : Fin 9, pos (386+j.val+1) ≤ pos (386+j.val)+640 := by decide +kernel
      have := check ⟨i-386,by omega⟩
      simpa [Nat.add_sub_of_le (show 386 ≤ i by omega)] using this
  · apply window; decide +kernel
  · apply window; decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · apply window; decide +kernel
  · apply window; decide +kernel
  · apply window; decide +kernel
  · decide
  · apply window; decide +kernel
  · decide +kernel

theorem optimal : (∃ x v t, Path x v t 475) ∧
    ∀ x v t n, Path x v t n → 475 ≤ n :=
  ⟨⟨_,_,_,witness⟩,fun _ _ _ _ p => lower p⟩

end Speedrun.Warps.Roof
#print axioms Speedrun.Warps.Roof.optimal
