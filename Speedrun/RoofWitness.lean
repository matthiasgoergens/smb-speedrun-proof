import Speedrun.Roof
import Speedrun.DashWitness

namespace Speedrun.Warps.Roof
open World11

private def opening (i : Nat) : Dash.Sample :=
  { Dash.witness i with x := (Dash.witness i).x - 4096 }

private def vel (i : Nat) : Int :=
  if i ≤ 386 then 10240
  else if i ≤ 424 then max (-6144) (2624 + 416*(396-(i : Int)))
  else max (-10240) (-6144 - 456*((i : Int)-424))

private def pos (i : Nat) : Int :=
  if i ≤ 32 then (opening i).x
  else if i ≤ 386 then 640*(i : Int) - 4784
  else if i ≤ 396 then 244992 - ramp 2624 (396-i)
  else if i ≤ 424 then 244992 + retreat 2624 (i-396)
  else if i ≤ 433 then 239600 + sprint (i-424)
  else 234800 - 640*((i : Int)-433)

private theorem window {a b : Nat} {P : Nat → Prop}
    (ok : ∀ j : Fin (b-a), P (a+j.val)) (i : Nat) (lo : a ≤ i) (hi : i < b) :
    P i := by
  simpa [Nat.add_sub_of_le lo] using ok ⟨i-a,by omega⟩

set_option maxHeartbeats 2000000 in
theorem witness : Path pos vel 396 475 := by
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
    · have check : ∀ j : Fin 10, pos (386+j.val+1) ≤ pos (386+j.val)+640 := by decide +kernel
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
