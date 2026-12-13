import Speedrun.WalkCap

namespace Speedrun.Warps.Skid
open Selector Offsets

def LateCalls (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int)
    (f : Nat → Nat) (air : Nat → Bool) :=
  ∀ i, 14 ≤ i → i < 21 →
    Call rom i (x (b+i)) (x (b+i+1)) (v i) (v (i+1)) (f i) (f (i+1)) (air i)

/-- While facing Right at or above speed byte 25, the undoubled
gain is at most 228. Below that threshold grant a fresh jump all
the way to 6855, even multiple times. -/
theorem rightPrice (code : MotionCode rom) (r : Recovery.Trace x b 21 v f)
    (calls : LateCalls rom x b v f air)
    (right : ∀ i, 15 ≤ i → i ≤ 20 → 6400 ≤ v i → f i = 1) :
    lost x b + 7424 ≤ lost x (b+21) := by
  have step (j : Nat) (lo : 15 ≤ j) (hi : j ≤ 20) :
      v (j+1) ≤ max 6855 (v j + 228) := by
    by_cases fast : 6400 ≤ v j
    · have := ((calls j (by omega) (by omega)).walkCap code (by omega)).1 (right j lo hi fast)
      omega
    have := (r.step j (by omega)).gain
    omega
  have speed (i : Nat) (time : i < 6) : v (16+i) ≤ 6855 + 228*(i : Int) := by
    induction i with
    | zero =>
      have fifteen : v 15 ≤ 6575 := (r.early (i := 15) (by decide) (by decide)).1
      have h : v 16 ≤ max 6855 (v 15 + 228) := step 15 (by decide) (by decide)
      simp
      omega
    | succ i ih =>
      have := ih (by omega)
      have := step (16+i) (by omega) (by omega)
      rw [← Nat.add_assoc]
      omega
  have tail : Window x (b+15) 6 (fun i ↦ 6855 + 228*(i : Int)) := by
    intro i time
    have := speed i time
    have h := r.move (15+i) (by omega)
    rw [show 15+i+1 = 16+i by omega] at h
    rw [Nat.add_assoc b 15 i]
    dsimp only
    omega
  have loss := charge tail
  rw [show deficit (fun i ↦ 6855 + 228*(i : Int)) 6 = 1104 by decide,
    show b+15+6 = b+21 by omega] at loss
  have := (pairedRecovery r).1
  unfold lost at *
  omega

theorem Call.airFacing (code : MotionCode rom)
    (call : Call rom i x y v w face next air) (fly : air = true) : face = next := by
  obtain ⟨s,reg,f,pad,buttons,_,_,_,_,_,ram,_,filter,_,_,_,⟨p,h,t,_,table⟩,_,rfl,seen⟩ := call
  have cap : (s.ram 0x456).toNat < 128 := by
    change (limits s.ram).right.val < 128
    rw [table]
    cases p <;> cases h <;> cases t <;> decide
  unfold coord at seen
  rw [motion_facing code pad.air s reg buttons filter cap
    (fun q u d ↦ decide (d.toNat = next ∧
      ((q.position.units = y ∧ u.units = w) ∨ (y ≤ x ∧ w ≤ 255)))),decide_eq_true_eq] at seen
  simpa [facing,fly,ram] using seen.1

theorem Call.groundedTurn (code : MotionCode rom)
    (call : Call rom i x y v w face next air) (right : face = 1) (away : next ≠ 1) :
    air = false := by
  by_cases fly : air = true
  · exact False.elim (away ((call.airFacing code fly).symm.trans right))
  simp_all

/-- The first high-speed move ending away from Right must have
started at high speed facing Right. It cannot be airborne. -/
theorem turnBack (code : MotionCode rom) (r : Recovery.Trace x b 21 v f)
    (calls : LateCalls rom x b v f air)
    (candidate : FourTwo.Contender x a b) (late : 14192 < lost x b) :
    ∃ i, 15 ≤ i ∧ i < 20 ∧ 6400 ≤ v i ∧ f i = 1 ∧ air i = false ∧
      6400 ≤ v (i+1) ∧ f (i+1) ≠ 1 := by
  apply Classical.byContradiction
  intro none
  have right (i : Nat) (lo : 15 ≤ i) (hi : i ≤ 20) (high : 6400 ≤ v i) : f i = 1 := by
    have all (j : Nat) (start : 14 ≤ j) (endpt : j ≤ 20) (fast : 6400 ≤ v j) : f j = 1 := by
      induction start with
      | refl =>
        have upper : v 14 ≤ 6159 := (r.early (i := 14) (by decide) (by decide)).1
        omega
      | @step j prev ih =>
        change 14 ≤ j at prev
        change 6400 ≤ v (j+1) at fast
        change f (j+1) = 1
        apply Classical.byContradiction
        intro away
        have := (r.step j (by omega)).gain
        have call := calls j prev (by omega)
        have pre : 6400 ≤ v j := by
          by_cases low : v j < 6400
          · have := (call.walkCap code (by omega)).2 low (.inl away)
            omega
          omega
        have face := ih (by omega) pre
        have ground := call.groundedTurn code face away
        have : 15 ≤ j := by
          have upper : v 14 ≤ 6159 := (r.early (i := 14) (by decide) (by decide)).1
          by_cases h : j = 14
          · subst j
            omega
          omega
        exact none ⟨j,this,by omega,pre,face,ground,fast,away⟩
    exact all i (by omega) hi high
  have := rightPrice code r calls right
  have := candidate.2.1
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.turnBack
