import Speedrun.RaisedWall

namespace Speedrun.Warps.Raised
open NES World11.Accel

private theorem retreat (d : Drive v blocked air w) (lo : 0 ≤ v) : -456 ≤ w := by
  cases d with
  | coast => omega
  | friction u p hot turn m range land base =>
    have := (friction_change u p hot turn m land range).loss
    have : (physics false p hot false turn).adder ≤ 456 := by
      cases p <;> cases hot <;> cases turn <;> decide
    omega

/-- A skid reset can give positive integer speed on move two.
If so the first move lost at most two sixteenths and the second
recovered at least one. A third positive step reaches the wall. -/
theorem third (contact : 2419*256 ≤ a.x) (forward : 0 ≤ a.v)
    (one : Move a b s c) (two : Move s c t d) (three : Move t d u e) :
    u.v ≤ 711 := by
  obtain ⟨w,d3,r3⟩ := three
  by_cases slow : t.v ≤ 255
  · have := d3.gain
    cases r3 <;> omega
  have close : 2419*256-16 ≤ t.x := by
    obtain ⟨v,d1,r1⟩ := one
    obtain ⟨q,d2,r2⟩ := two
    have := retreat d1 forward
    cases r1 with
    | push _ _ stop mask =>
      subst c
      have := d2.stop stop.1 stop.2
      cases r2 <;> omega
    | clear | away => cases r2 <;> omega
  cases r3 <;> omega

/-- The only correlations needed once speed exceeds 711.
A double running increment requires ending facing right.
Starting facing right prevents the double increment. -/
def Directed (s t : State) :=
  256 ≤ s.v → s.v < 6400 →
    t.v ≤ max 711 (s.v + if right s then 228 else if right t then 456 else 416)

theorem directed_rule (r : Rule 22 s t m u a p) : Directed s t := by
  intro lo hi
  have h := speed (last := false) r (by simp)
  simp only [cap,gain, Bool.false_eq_true,↓reduceIte] at h
  cases f : right s <;> cases g : right t <;> simp [f,g,show ¬6400 ≤ s.v by omega] at h ⊢ <;> omega

/-- Keep the original airborne relaxation as well. It does not
record facing consistency across these two moves. -/
def Release (u v z : State) :=
  (v.air = true ∧ z.air = true) ∨ (Directed u v ∧ Directed v z)

private theorem advance (step : Move s b t c) (slow : s.v ≤ n) (nz : 0 ≤ n)
    (cap : n+456 < 4096) (near : s.x < 2423*256) :
    t.x < 2423*256 ∧ t.v ≤ n+456 := by
  obtain ⟨w,d,r⟩ := step
  have := d.gain
  cases r <;> omega

private theorem limit (slow : u.v ≤ 711) (four : Move u e v f) (five : Move v f z g)
    (modes : Release u v z) : z.v ≤ releaseLimit (right z) := by
  obtain ⟨w,d,r⟩ := four
  obtain ⟨q,a,p⟩ := five
  rcases modes with ⟨air,rise⟩ | ⟨turn,next⟩
  · rw [air] at d
    rw [rise] at a
    have := (d.flying (by omega)).1
    have vv : v.v ≤ 1127 := by cases r <;> omega
    have := (a.flying (by omega)).1
    unfold releaseLimit
    split <;> cases p <;> omega
  have vv : v.v ≤ if right v then 1167 else 1127 := by
    by_cases lo : 256 ≤ u.v
    · have := turn lo (by omega)
      cases h : right u <;> cases k : right v <;> simp [h,k] at this ⊢ <;> omega
    have := d.gain
    split <;> cases r <;> omega
  unfold releaseLimit
  by_cases lo : 256 ≤ v.v
  · have := next lo (by split at vv <;> omega)
    cases h : right v <;> cases k : right z <;> simp [h,k] at vv this ⊢ <;> omega
  have := a.gain
  split <;> cases p <;> omega

theorem fiveModes (contact : 2419*256 ≤ a.x) (near : a.x < 2423*256) (forward : 0 ≤ a.v)
    (stopped : a.v ≤ 255) (one : Move a b s c) (two : Move s c t d)
    (three : Move t d u e) (four : Move u e v f) (five : Move v f z g)
    (modes : Release u v z) : Start z := by
  have slow := third contact forward one two three
  obtain ⟨sx,sv⟩ := advance one stopped (by decide) (by decide) near
  obtain ⟨tx,tv⟩ := advance two sv (by decide) (by decide) sx
  have ux := (advance three tv (by decide) (by decide) tx).1
  obtain ⟨vx,vv⟩ := advance four slow (by decide) (by decide) ux
  have zx := (advance five vv (by decide) (by decide) vx).1
  have top := limit slow four five modes
  obtain ⟨_,_,r⟩ := five
  cases r with
  | clear => exact .inl ⟨by omega,top⟩
  | away | push => exact .inr ⟨zx,by omega⟩

/-- The stronger claim about the second speed fails in this
relaxation. Lose two sixteenths and recover just one with a skid
reset. No claim of reachability from power-on is made. -/
theorem skidExample :
    ∃ a s t : State, a.x = 2419*256 ∧ a.v = 0 ∧ Move a true s false ∧
      Move s false t false ∧ t.v = 456 ∧ t.x = 2419*256-16 := by
  refine ⟨⟨2419*256,0,2,1,true,false⟩,⟨2419*256-32,-456,2,2,true,true⟩,
    ⟨2419*256-16,456,1,1,true,false⟩,rfl,rfl,?_,?_,rfl,rfl⟩
  · exact ⟨_,.friction (v := 0) (air := true) (blocked := true) ⟨0,0⟩ .run true true 2 (by unfold Velocity.bounded; decide)
      (by decide) (.inl rfl) (by decide) (by decide),.clear (by decide) (by decide) (by decide)⟩
  · exact ⟨456,.friction ⟨0,0⟩ .run true true 1 (by unfold Velocity.bounded; decide)
      (by decide) (.inr ⟨rfl,rfl⟩) (by decide) (by decide),.clear (by decide) rfl rfl⟩

end Speedrun.Warps.Raised

#print axioms Speedrun.Warps.Raised.directed_rule
#print axioms Speedrun.Warps.Raised.fiveModes
