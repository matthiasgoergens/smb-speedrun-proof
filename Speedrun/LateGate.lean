import Speedrun.GateSpan

namespace Speedrun.Warps.WorldStore
open Skid FreezeSearch Offsets

/-- If the second move stops short of pixel 469, try moves three
and ten. A slow move at either end leaves moves two and nine rapid. -/
private theorem lateIndices (miss : MissLimits x a b) (len : a+11 ≤ b)
    (cost : slip x a b ≤ 463) (low : x (a+3) < 469*256)
    (first : x (a+1) < 468*256 → x (a+2)-x (a+1) ≤ 32)
    (two : x (a+1)+32 < 468*256 → x (a+3) ≤ x (a+1)+96) :
    ∃ i, a+2 ≤ i ∧ i ≤ a+3 ∧ 33 ≤ x (i+1)-x i ∧
      33 ≤ x (i+7+1)-x (i+7) ∧
      (65 ≤ x (i+7+1)-x (i+7) ∨ 33 ≤ x (i+7)-x (i+7-1)) ∧
      (i = a+2 → 468*256 ≤ x (a+1)+32) := by
  have cap := miss.1
  have back : x (a+3)-x (a+2) ≤ 256 := cap (a+2) (by omega) (by omega)
  have mid := driftSegment cap (p := a+3) (q := a+9) (by omega) (by omega) (by omega)
  have endpt := driftSegment cap (p := a+11) (q := b) (by omega) (by omega) (by omega)
  have slow (t : Nat) (which : t = a+3 ∨ t = a+10) (small : x (t+1)-x t ≤ 32) :
      241 ≤ x (a+3)-x (a+2) ∧ 241 ≤ x (a+10)-x (a+9) ∧ 468*256 ≤ x (a+1)+32 := by
    have := driftSegment cap (p := a+3) (q := t) (by omega) (by omega) (by omega)
    have := driftSegment cap (p := t+1) (q := b) (by omega) (by omega) (by omega)
    unfold slip at cost
    have others := (miss.2 (a+1) t (by omega) (by omega) (by omega)
      (first (by omega)) small).2.2
    have := others (a+2) (by omega) (by omega) (by omega) (by omega)
    exact ⟨this,others (a+9) (by omega) (by omega) (by omega) (by omega),by omega⟩
  by_cases weak : x (a+4)-x (a+3) ≤ 32 ∨ x (a+11)-x (a+10) ≤ 32
  · obtain ⟨t,which,small⟩ : ∃ t, (t = a+3 ∨ t = a+10) ∧ x (t+1)-x t ≤ 32 := by
      rcases weak with h | h
      · exact ⟨a+3,.inl rfl,h⟩
      exact ⟨a+10,.inr rfl,h⟩
    have := slow t which small
    refine ⟨a+2,by omega,by omega,?_,?_,.inl ?_,by omega⟩
    all_goals simp only [Nat.add_assoc, Nat.reduceAdd]; omega
  unfold slip at cost
  refine ⟨a+3,by omega,by omega,?_,?_,?_,by omega⟩
  · change 33 ≤ x (a+4)-x (a+3)
    omega
  · change 33 ≤ x (a+11)-x (a+10)
    omega
  change 65 ≤ x (a+11)-x (a+10) ∨ 33 ≤ x (a+10)-x (a+9)
  omega

/-- The two small moves at the left edge are the only exception
to a separated pair through 463 subpixels of loss. -/
def EdgeCase (x : Nat → Int) (a b : Nat) :=
  b = a+10 ∧ 468*256-16 ≤ x (a+1) ∧ x (a+1) < 468*256 ∧
    17 ≤ x (a+2)-x (a+1) ∧ x (a+2)-x (a+1) ≤ 32 ∧
    17 ≤ x (a+3)-x (a+2) ∧ x (a+3)-x (a+2) ≤ 32 ∧
    475*256+48 ≤ x b ∧ x b < 475*256+64 ∧
    ∀ t, a+3 ≤ t → t < b → 241 ≤ x (t+1)-x t ∧ x (t+1)-x t ≤ 256

theorem lateGate (code : DriftCode rom) (feet : ClearFeet rom)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (motion : MotionPrefix x a b) (right : x (a+1) < 469*256)
    (approach : x (a+1)<468*256 → Approach rom x a)
    (len : a+10 ≤ b) (loss : slip x a b ≤ 463) :
    (∃ i j, RestartGate x a b i j) ∨ EdgeCase x a b := by
  have miss := missLimits candidate opening motion loss
  have cap := miss.1
  have time := (Skid.shortlist candidate opening).1
  have first (low : x (a+1)<468*256) : x (a+2)-x (a+1) ≤ 32 :=
    (approach low).first code.pair.movement code.pair.wall feet low (cap _ (by omega) (by omega))
  have near : 467*256+64 ≤ x (a+1) := by
    apply Int.le_of_not_gt
    intro low
    have := ((approach (by omega)).loss code.pair.movement code.pair.wall feet cap
      (by omega)).2.1 low
    omega
  by_cases late : a+11 ≤ b ∧ x (a+3) < 469*256
  · obtain ⟨i,lo,hi,start,stop,endpt,margin⟩ := lateIndices miss late.1 loss late.2 first
      (fun small ↦ (approach (by omega)).two code.pair.movement code.pair.wall feet cap
        (by omega) small)
    have := driftSegment cap (p := a+1) (q := i+1) (by omega) (by omega) (by omega)
    have := driftSegment cap (p := i+1) (q := b) (by omega) (by omega) (by omega)
    have := driftSegment cap (p := a+1) (q := i+7+1) (by omega) (by omega) (by omega)
    unfold slip at loss
    refine .inl ⟨i,i+7,⟨by omega,by omega,by omega,.inl start,by omega,by omega,by omega,?_⟩,
      by omega,by omega,by unfold slip; omega,by omega,.inl ⟨stop,endpt⟩⟩
    intro t lt le
    have := driftSegment cap (p := a+1) (q := t+1) (by omega) (by omega) (by omega)
    have := driftSegment cap (p := t+1) (q := b) (by omega) (by omega) (by omega)
    omega
  obtain ⟨_,_,_,_,_,_,rise,_,v,f,trace,_⟩ := candidate.1
  have := (pairedRecovery trace).1
  have tail := driftSegment cap (p := a+3) (q := b) (by omega) (by omega) (by omega)
  by_cases edge : b = a+10 ∧ x (a+1) < 468*256 ∧ x (a+3)-x (a+2) ≤ 32
  · obtain ⟨short,low,small⟩ := edge
    have one := first low
    obtain ⟨l,r,rest⟩ := miss.2 (a+1) (a+2) (by omega) (by omega) (by omega) one small
    exact .inr ⟨short,by omega,low,l,one,r,small,by omega,by omega,fun t lo hi ↦
      ⟨rest t (by omega) hi (by omega) (by omega),cap t (by omega) hi⟩⟩
  obtain ⟨i,j,lo,front,gap,hi,ten,start,stop,endpt⟩ :=
    gateIndices miss len (fun short one two ↦ by omega)
  have := driftSegment cap (p := a+1) (q := i+1) (by omega) (by omega) (by omega)
  have := driftSegment cap (p := i+1) (q := b) (by omega) (by omega) (by omega)
  have := driftSegment cap (p := a+1) (q := j+1) (by omega) (by omega) (by omega)
  unfold slip at loss
  refine .inl ⟨i,j,⟨lo,gap,hi,start,stop,by omega,by omega,?_⟩,
    by omega,by omega,by unfold slip; omega,by omega,endpt⟩
  intro t lt le
  have := driftSegment cap (p := a+1) (q := t+1) (by omega) (by omega) (by omega)
  have := driftSegment cap (p := t+1) (q := b) (by omega) (by omega) (by omega)
  have second : x (a+3)-x (a+2) ≤ 256 := cap (a+2) (by omega) (by omega)
  by_cases low : x (a+1)<468*256
  · have := first low
    have : a+2 ≤ i := by
      apply Nat.le_of_not_gt
      intro h
      rw [show i=a+1 by omega,show a+1+1=a+2 by omega] at start
      omega
    omega
  by_cases eq : t+1 = a+3
  · have : x (t+1) = x (a+3) := congrArg x eq
    omega
  omega

#print axioms lateGate
end Speedrun.Warps.WorldStore
