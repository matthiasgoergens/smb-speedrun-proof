import Speedrun.SkidFlight

namespace Speedrun.Warps.Skid
open Selector NES World11.Accel Offsets

/-- At positive speed a right-facing player has an undoubled
adder. Below the run threshold, a move ending away from Right
cannot break the walk cap, even on landing. -/
theorem Call.walkTurn (code : MotionCode rom) (call : Call rom i x y v w face next air)
    (pos : 256 ≤ v) :
    (face = 1 → w ≤ v + 228) ∧ (v < 6400 → (next ≠ 1 ∨ air = true) → w ≤ 6399) ∧
    (face = 1 → next ≠ 1 → w ≤ 6399 ∨ w ≤ v - 152) := by
  obtain ⟨s,reg,f,pad,buttons,ready,rfl,rfl,_,speed,faceEq,raw,filter,spring,
    start,margin,land,table,rfl,observed⟩ := call
  have eq := table pos
  have right : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [eq]
    cases f.mode pad <;> cases f.fast <;> cases f.turn <;> decide
  unfold coord at observed
  rw [motion_facing code pad.air s reg buttons filter right
    (fun q u d ↦ decide (d.toNat = next ∧
      ((q.position.units = y ∧ u.units = w) ∨ (y ≤ x ∧ w ≤ 255)))),decide_eq_true_eq] at observed
  obtain ⟨rfl,⟨_,rfl⟩|⟨_,slow⟩⟩ := observed
  case inr => omega
  have base : (f.base pad).units = f.velocity.units ∨ (f.base pad).units = 0 := by
    unfold Frame.base
    split
    · exact .inr rfl
    exact .inl rfl
  have dir := ready.2 pos
  unfold nextSpeed
  split
  · rename_i neutral
    rw [speed]
    simp only [facing,neutral.1,true_or,↓reduceIte,faceEq]
    omega
  rw [speed,eq]
  have dry : f.mode pad ≠ .swim := by
    unfold Frame.mode
    repeat' split
    all_goals decide
  have change := friction_change _ _ f.fast f.turn buttons dry (f.base_bounded pad ready)
  constructor
  · intro face
    have turn : f.turn = false := by simp [Frame.turn,face,dir]
    have adder : (physics false (f.mode pad) f.fast false f.turn).adder ≤ 228 := by
      rw [turn]
      cases f.mode pad <;> cases f.fast <;> decide
    have := change.gain
    omega
  have walk (away : (facing s.ram pad.air 0x33).toNat ≠ 1 ∨ pad.air = true)
      (low : f.velocity.units < 6400 ∨ (f.face = 1 ∧ pad.air ≠ true)) : f.mode pad = .walk := by
    unfold Frame.mode
    split
    · rename_i flying
      simp [flying] at low
      simp [show ¬ 25 ≤ f.magnitude by unfold Frame.magnitude; omega]
    split
    · rename_i ground run
      simp [facing,ground,← BitVec.toNat_inj,raw,run.1,dir,write] at away
    rfl
  have bound (mode : f.mode pad = .walk) :
      ((f.base pad).friction (physics false (f.mode pad) f.fast false f.turn) buttons).units ≤ 6399 ∨
      ((f.base pad).friction (physics false (f.mode pad) f.fast false f.turn) buttons).units ≤
        f.velocity.units - 152 := by
    by_cases odd : buttons.val % 2 = 1
    · exact .inl (change.walk mode odd)
    have size : 152 ≤ (physics false (f.mode pad) f.fast false f.turn).adder ∧
        (physics false (f.mode pad) f.fast false f.turn).adder ≤ 456 := by
      rw [mode]
      cases f.fast <;> cases f.turn <;> decide
    rcases base with base | base
    · have := change.brake (by omega) (by omega)
      omega
    have := change.gain
    omega
  constructor
  · intro low away
    have := bound (walk away (.inl low))
    omega
  intro face away
  have ground : pad.air ≠ true := fun fly ↦ by simp [facing,fly,faceEq,face] at away
  exact bound (walk (.inl away) (.inr ⟨face,ground⟩))

theorem Call.walkCap (code : MotionCode rom) (call : Call rom i x y v w face next air)
    (pos : 256 ≤ v) :
    (face = 1 → w ≤ v + 228) ∧ (v < 6400 → (next ≠ 1 ∨ air = true) → w ≤ 6399) := by
  have h := call.walkTurn code pos
  refine ⟨h.1,fun low away ↦ ?_⟩
  exact h.2.1 low away

def CapCalls (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int)
    (f : Nat → Nat) (air : Nat → Bool) :=
  ∀ i, 14 ≤ i → i < 16 →
    Call rom i (x (b+i)) (x (b+i+1)) (v i) (v (i+1)) (f i) (f (i+1)) (air i)

theorem sixteenPrice (r : Recovery.Trace x b 21 v f) (sixteen : v 16 ≤ 6855) :
    lost x b + 7216 ≤ lost x (b+21) := by
  have speed (i : Nat) (time : i < 6) : v (16+i) ≤ 6855 + 456*(i : Int) := by
    induction i with
    | zero => simpa using sixteen
    | succ i ih =>
      have := ih (by omega)
      have := (r.step (16+i) (by omega)).gain
      rw [← Nat.add_assoc]
      omega
  have tail : Window x (b+15) 6 (fun i ↦ 6855 + 456*(i : Int)) := by
    intro i time
    have := speed i time
    have h := r.move (15+i) (by omega)
    rw [show 15+i+1 = 16+i by omega] at h
    rw [Nat.add_assoc b 15 i]
    dsimp only
    omega
  have loss := charge tail
  rw [show deficit (fun i ↦ 6855 + 456*(i : Int)) 6 = 896 by decide,
    show b+15+6 = b+21 by omega] at loss
  have := (pairedRecovery r).1
  unfold lost at *
  omega

/-- Two local calls suffice. Move fifteen can break the walk cap
only by facing Right, which limits the next gain to 228. -/
theorem walkPrice {air : Nat → Bool} (code : MotionCode rom) (r : Recovery.Trace x b 21 v f)
    (calls : CapCalls rom x b v f air) :
    lost x b + 7216 ≤ lost x (b+21) := by
  have fifteen : v 15 ≤ 6575 := (r.early (i := 15) (by decide) (by decide)).1
  have away : f 15 ≠ 1 → v 15 ≤ 6399 := by
    have upper : v 14 ≤ 6159 := (r.early (i := 14) (by decide) (by decide)).1
    by_cases pos : 256 ≤ v 14
    · exact ((calls 14 (by decide) (by decide)).walkCap code pos).2 (by omega) ∘ Or.inl
    have := (r.step 14 (by decide)).gain
    simp only [Nat.reduceAdd] at *
    omega
  have sixteen : v 16 ≤ 6855 := by
    have := (r.step 15 (by decide)).gain
    have right (pos : 256 ≤ v 15) := ((calls 15 (by decide) (by decide)).walkCap code pos).1
    simp only [Nat.reduceAdd] at *
    omega
  exact sixteenPrice r sixteen

theorem walkDeadline (code : MotionCode rom) (candidate : FourTwo.Contender x a b)
    (r : Recovery.Trace x b 21 v f) (calls : CapCalls rom x b v f air) :
    lost x b ≤ 14400 := by
  have := walkPrice code r calls
  have := candidate.2.1
  omega

theorem exclude199 (code : MotionCode rom) (r : Recovery.Trace x 213 21 v f)
    (calls : CapCalls rom x 213 v f air) (release : x 213 ≤ 121872) :
    ¬ FourTwo.Contender x 199 213 := by
  intro candidate
  have := walkDeadline code candidate r calls
  unfold lost at this
  omega

/-- Keep the walk cap for three moves. Grant the full doubled
running acceleration as soon as those three calls finish. -/
theorem cappedPrice (r : Recovery.Trace x b 21 v f)
    (sixteen : v 16 ≤ 6399) (seventeen : v 17 ≤ 6399) :
    lost x b + 7536 ≤ lost x (b+21) := by
  have speed (i : Nat) (time : i < 6) :
      v (16+i) ≤ 6399 + 456*max 0 ((i : Int)-1) := by
    induction i with
    | zero => exact sixteen
    | succ i ih =>
      by_cases zero : i = 0
      · subst i
        exact seventeen
      have := ih (by omega)
      have := (r.step (16+i) (by omega)).gain
      rw [← Nat.add_assoc]
      omega
  have tail : Window x (b+15) 6 (fun i ↦ 6399 + 456*max 0 ((i : Int)-1)) := by
    intro i time
    have := speed i time
    have h := r.move (15+i) (by omega)
    rw [show 15+i+1 = 16+i by omega] at h
    rw [Nat.add_assoc b 15 i]
    dsimp only
    omega
  have loss := charge tail
  rw [show deficit (fun i ↦ 6399 + 456*max 0 ((i : Int)-1)) 6 = 1216 by decide,
    show b+15+6 = b+21 by omega] at loss
  have := (pairedRecovery r).1
  unfold lost at *
  omega

def CrossingCalls (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int)
    (f : Nat → Nat) (air : Nat → Bool) :=
  ∀ i, 14 ≤ i → i < 17 →
    Call rom i (x (b+i)) (x (b+i+1)) (v i) (v (i+1)) (f i) (f (i+1)) (air i)

def GroundCrossing (v : Nat → Int) (f : Nat → Nat) (air : Nat → Bool) :=
  ∃ i, 14 ≤ i ∧ i < 17 ∧ 5944 ≤ v i ∧ v i < 6400 ∧
    air i = false ∧ f (i+1) = 1 ∧ 6400 ≤ v (i+1)

theorem crossing (code : MotionCode rom) (candidate : FourTwo.Contender x a b)
    (r : Recovery.Trace x b 21 v f) (calls : CrossingCalls rom x b v f air)
    (late : 14080 < lost x b) : GroundCrossing v f air := by
  apply Classical.byContradiction
  intro none
  have cap (i : Nat) (lo : 14 ≤ i) (hi : i ≤ 17) : v i ≤ 6399 := by
    induction lo with
    | refl =>
      have upper : v 14 ≤ 6159 := (r.early (i := 14) (by decide) (by decide)).1
      omega
    | @step j prev ih =>
      change v (j+1) ≤ 6399
      have := ih (by omega)
      have := (r.step j (by omega)).gain
      by_cases high : 6400 ≤ v (j+1)
      · have h := ((calls j prev hi).walkCap code (by omega)).2 (by omega)
        have notAir : air j ≠ true := fun fly ↦ by have := h (.inr fly); omega
        have right : f (j+1) = 1 := by
          apply Classical.byContradiction
          intro away
          have := h (.inl away)
          omega
        exact False.elim (none ⟨j,prev,hi,by omega,by omega,Bool.eq_false_iff.mpr notAir,right,high⟩)
      omega
  have := cappedPrice r (cap 16 (by decide) (by decide)) (cap 17 (by decide) (by decide))
  have := candidate.2.1
  omega

theorem scheduleCrossing (code : MotionCode rom) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (r : Recovery.Trace x b 21 v f)
    (calls : CrossingCalls rom x b v f air)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (shortfall : 1024 ≤ slip x a b) : GroundCrossing v f air := by
  apply crossing code candidate r calls
  obtain ⟨_,_,_,_,_,_,cases⟩ := (schedule candidate opening).2.2 left right
  have := cases shortfall
  unfold lost
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.walkPrice
#print axioms Speedrun.Warps.Skid.exclude199
#print axioms Speedrun.Warps.Skid.cappedPrice
#print axioms Speedrun.Warps.Skid.scheduleCrossing
