import Speedrun.FallingBand

namespace Speedrun.Warps.Skid

/-- The Boolean records whether the initial gravity is still available.
Allow arbitrary hold length and a speed clamp once falling. -/
inductive MediumFlight : Bool → Int → Int → Prop
  | launch (y : Int) (aligned : y%4096 = 0) : MediumFlight true y (-1024)
  | held : MediumFlight true y v → MediumFlight true (y+v) (v+30)
  | fall : MediumFlight holding y v →
      (w = v+96 ∨ 1024 ≤ w) → MediumFlight false (y+v) w

private def height (h m : Int) :=
  -1024*(h+m) + 15*h*(h-1) + 30*h*m + 48*m*(m-1)

private theorem exactPhase (flight : MediumFlight holding y v) (slow : v ≤ 15) :
    ∃ h m : Nat, (holding = true → m = 0) ∧ v = -1024 + 30*(h : Int) + 96*m ∧
      y%4096 = height h m % 4096 := by
  induction flight with
  | launch y aligned => exact ⟨0,0,fun _ ↦ rfl,by decide,aligned.trans (by decide)⟩
  | @held y v _ ih =>
    obtain ⟨h,m,zero,speed,pos⟩ := ih (by omega)
    specialize zero rfl
    subst m
    refine ⟨h+1,0,fun _ ↦ rfl,by omega,?_⟩
    have step : height (↑(h+1 : Nat)) 0 = height h 0 + v := by
      rw [speed]
      simp only [height, Int.natCast_add, Int.natCast_one, Int.natCast_zero]
      grind
    rw [Int.natCast_zero,step]
    rw [Int.add_emod,pos,← Int.add_emod,Int.natCast_zero]
  | @fall holding y v w _ clamp ih =>
    have advance : w = v+96 := clamp.resolve_right (by omega)
    obtain ⟨h,m,_,speed,pos⟩ := ih (by omega)
    refine ⟨h,m+1,by simp,by rw [advance,speed]; grind,?_⟩
    have step : height h (↑(m+1 : Nat)) = height h m + v := by
      rw [speed]
      simp only [height, Int.natCast_add, Int.natCast_one]
      grind
    rw [step,Int.add_emod,pos,← Int.add_emod]

theorem MediumFlight.phase (flight : MediumFlight holding y v) (slow : v ≤ 15) :
    MediumPhase y v := by
  obtain ⟨h,m,_,speed,pos⟩ := exactPhase flight slow
  exact ⟨h,m,speed,pos⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.MediumFlight.phase
