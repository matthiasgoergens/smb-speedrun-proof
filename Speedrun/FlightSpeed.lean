import Speedrun.SkidFlight

namespace Speedrun.Warps.Skid
open Selector NES World11.Accel

/-- Below the first wall's five-move speed bound, a positive
increase can only come from filtered Right, with no clipping. -/
theorem increasingFriction (u : Velocity) (p : Pace) (h t : Bool) (buttons : Fin 4)
    (land : p ≠ .swim) (lo : 0 ≤ u.units) (hi : u.units ≤ 2815)
    (gain : u.units < (u.friction (physics false p h false t) buttons).units) :
    (u.friction (physics false p h false t) buttons).units =
      u.units + (physics false p h false t).adder ∧ buttons.val % 2 = 1 := by
  have range : u.bounded false := by
    unfold Velocity.units at lo hi
    unfold Velocity.bounded speedLimit
    simp
    omega
  have odd : buttons.val % 2 = 1 := by
    by_cases pos : 256 ≤ u.units
    · have := (friction_change _ _ h t buttons land range).brake pos
      omega
    have zero : u.speed.val = 0 := by
      simp only [Velocity.units,signedByte] at lo pos
      split at lo <;> split at pos <;> omega
    have left : signedByte (physics false p h false t).left ≤ -24 := by
      cases p <;> cases h <;> cases t <;> first | contradiction | decide
    have := u.adjust_exact (physics false p h false t) false
      (by simp [signedByte,zero]) (by cases p <;> cases h <;> cases t <;> decide) (by cases p <;> cases h <;> cases t <;> decide)
      (by cases p <;> cases h <;> cases t <;> decide)
    simp only [Velocity.friction,zero,↓reduceIte] at gain
    split at gain
    · omega
    by_cases even : buttons.val % 2 = 0
    · simp only [even,show decide (0 = (1 : Nat)) = false by decide] at gain
      simp only [Bool.false_eq_true,↓reduceIte,Velocity.units] at *
      omega
    omega
  have exactStep := u.adjust_exact (physics false p h false t) true
    (by unfold Velocity.units at lo hi; omega) (by cases p <;> cases h <;> cases t <;> decide)
    (by cases p <;> cases h <;> cases t <;> decide) (by cases p <;> cases h <;> cases t <;> decide)
  have right : 24 ≤ signedByte (physics false p h false t).right := by
    cases p <;> cases h <;> cases t <;> first | contradiction | decide
  have size : (physics false p h false t).adder ≤ 456 := by
    cases p <;> cases h <;> cases t <;> decide
  refine ⟨?_,odd⟩
  simp only [Velocity.friction,show buttons.val ≠ 0 by omega,↓reduceIte,odd,decide_true]
  simp only [Velocity.units,↓reduceIte] at *
  omega

theorem Call.airGain (code : MotionCode rom) (call : Call rom i x y v w face next air)
    (flying : air = true) (away : next ≠ 1) (lo : 0 ≤ v) (hi : v ≤ 2815)
    (moving : 512 ≤ w) (gain : v < w) :
    next = face ∧ y = (x + 16*(w/256)) % 16777216 ∧
    (w = v + 304 ∨ w = v + 416 ∨ (v ≤ 255 ∧ w = v + 456)) := by
  obtain ⟨s,reg,f,pad,buttons,ready,rfl,rfl,_,speed,faceEq,raw,filter,spring,
    start,margin,⟨p,h,t,land,eq⟩,table,rfl,observed⟩ := call
  have right : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [eq]
    cases p <;> cases h <;> cases t <;> decide
  unfold coord at observed
  rw [motion_facing code pad.air s reg buttons filter right
    (fun q u d ↦ decide (d.toNat = next ∧
      ((q.position.units = y ∧ u.units = w) ∨ (y ≤ x ∧ w ≤ 255)))),decide_eq_true_eq] at observed
  simp only [facing,flying,true_or,↓reduceIte,faceEq] at observed
  obtain ⟨dir,⟨pos,vel⟩|⟨_,slow⟩⟩ := observed
  case inr => omega
  rw [← dir] at away
  refine ⟨dir.symm,?_,?_⟩
  · rw [← vel]
    have units (u : Velocity) : u.units / 256 = signedByte u.speed := by
      unfold Velocity.units
      omega
    rw [units]
    unfold coord at start
    rw [← start]
    simp only [spring,PlayerX.playerMove,show (0 : Byte).toFin = 0 by rfl,↓reduceIte] at pos
    rw [← pos, (PlayerX.move_correct _ _).1,HorizontalPosition.integrate_units]
  · have base : velocity s.ram = f.velocity := by
      simpa [Frame.base,Frame.skid,flying] using speed
    unfold nextSpeed at vel
    split at vel
    · rw [base] at vel
      omega
    rw [base,eq] at vel
    have added := (increasingFriction _ p h t buttons land lo hi (vel.symm ▸ gain)).1
    rw [vel] at added
    by_cases low : 256 ≤ f.velocity.units
    · have mode : f.mode pad = .walk := by
        have mag : f.magnitude < 25 := by unfold Frame.magnitude; omega
        simp [Frame.mode,flying,Nat.not_le_of_lt mag]
      have turn : f.turn = true := by simp [Frame.turn,ready.2 low,away]
      have same := eq.symm.trans (table low)
      rw [same,mode,turn] at added
      cases fast : f.fast <;> rw [fast] at added <;> simp [physics] at added <;> omega
    cases p <;> cases h <;> cases t <;> simp [physics] at added <;> omega

/-- The first table may still use a stale magnitude. Subsequent
airborne moves stay below the threshold for the running table. -/
def FlightPath (x : Nat → Int) (b : Nat) (v : Nat → Int) (f : Nat → Nat) :=
  (∀ i < 5, f (i+1) = f i ∧ x (b+i+1) = (x (b+i) + 16*(v (i+1)/256)) % 16777216 ∧
    (v (i+1) = v i + 304 ∨ v (i+1) = v i + 416 ∨ (i = 0 ∧ v 1 = v 0 + 456))) ∧
  56 ≤ v 0 ∧
  (∃ i, 1 ≤ i ∧ i < 5 ∧ v (i+1) = v i + 416) ∧
  (v 1 ≤ 671 → ∃ i j, 1 ≤ i ∧ i < j ∧ j < 5 ∧
    v (i+1) = v i + 416 ∧ v (j+1) = v j + 416)

theorem FlightFive.path (code : MotionCode rom) (r : Recovery.Trace x b 21 v f)
    (calls : Calls rom x b v f air 5) (start : 0 ≤ v 0)
    (flight : FlightFive v f air) : FlightPath x b v f := by
  obtain ⟨_,first,all⟩ := flight
  have cap := r.start
  have every (i : Nat) (time : i < 5) :
      f (i+1) = f i ∧ x (b+i+1) = (x (b+i) + 16*(v (i+1)/256)) % 16777216 ∧
      (v (i+1) = v i + 304 ∨ v (i+1) = v i + 416 ∨ (i = 0 ∧ v 1 = v 0 + 456)) := by
    obtain ⟨fly,away,lo,hi⟩ := all i time
    have before : (i = 0 ∧ 0 ≤ v i ∧ v i ≤ 255 ∧ 512 ≤ v (i+1)) ∨
        (0 < i ∧ 512 ≤ v i ∧ v i ≤ 416*(i : Int)+295) := by
      by_cases zero : i = 0
      · subst i
        exact .inl ⟨rfl,start,cap,first⟩
      have prev := all (i-1) (by omega)
      rw [show i-1+1 = i by omega] at prev
      by_cases one : i = 1
      · subst i
        omega
      omega
    obtain ⟨same,pos,speeds⟩ := (calls i time).airGain code fly away
      (by omega) (by omega) (by omega) (by omega)
    refine ⟨same,pos,?_⟩
    by_cases zero : i = 0
    · subst i
      rcases speeds with g | g | ⟨_,g⟩
      · exact .inl g
      · exact .inr (.inl g)
      · exact .inr (.inr ⟨rfl,g⟩)
    omega
  have inc (i : Nat) (lo : 1 ≤ i) (hi : i < 5) :
      v (i+1) = v i + 304 ∨ v (i+1) = v i + 416 := by
    have := (every i hi).2.2
    omega
  have a : v 2 = v 1 + 304 ∨ v 2 = v 1 + 416 := inc 1 (by decide) (by decide)
  have b2 : v 3 = v 2 + 304 ∨ v 3 = v 2 + 416 := inc 2 (by decide) (by decide)
  have c : v 4 = v 3 + 304 ∨ v 4 = v 3 + 416 := inc 3 (by decide) (by decide)
  have d : v 5 = v 4 + 304 ∨ v 5 = v 4 + 416 := inc 4 (by decide) (by decide)
  have final : 2000 ≤ v 5 := (all 4 (by decide)).2.2.1
  have gain : v 1 ≤ max (v 0) 0 + 456 := (r.step 0 (by decide)).gain
  refine ⟨every,by omega,?_,?_⟩
  · by_cases h : v 2 = v 1 + 416
    · exact ⟨1,by decide,by decide,h⟩
    by_cases k : v 3 = v 2 + 416
    · exact ⟨2,by decide,by decide,k⟩
    by_cases l : v 4 = v 3 + 416
    · exact ⟨3,by decide,by decide,l⟩
    exact ⟨4,by decide,by decide,show v 5 = v 4 + 416 by omega⟩
  intro small
  apply Classical.byContradiction
  intro none
  have pair (i j : Nat) (lo : 1 ≤ i) (mid : i < j) (hi : j < 5) :
      v (i+1) ≠ v i + 416 ∨ v (j+1) ≠ v j + 416 := by
    exact Classical.or_iff_not_imp_left.mpr fun h k ↦
      none ⟨i,j,lo,mid,hi,Classical.byContradiction h,k⟩
  have := pair 1 2 (by decide) (by decide) (by decide)
  have := pair 1 3 (by decide) (by decide) (by decide)
  have := pair 1 4 (by decide) (by decide) (by decide)
  have := pair 2 3 (by decide) (by decide) (by decide)
  have := pair 2 4 (by decide) (by decide) (by decide)
  have := pair 3 4 (by decide) (by decide) (by decide)
  simp only [Nat.reduceAdd] at *
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.FlightFive.path
#print axioms Speedrun.Warps.Skid.Call.airGain
