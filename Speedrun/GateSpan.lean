import Speedrun.FirstEight

namespace Speedrun.Warps.WorldStore
open Skid FreezeSearch Offsets

/-- Two advances separated by at least seven moves. All probes after
the first fall inside the landing routine's horizontal range. -/
def GateSpan (x : Nat → Int) (a b i j : Nat) :=
  a+1 ≤ i ∧ i+7 ≤ j ∧ j < b ∧
    (33 ≤ x (i+1)-x i ∨ (0 < x (i+1)-x i ∧ x (i+1)/256 = 469)) ∧
    0 < x (j+1)-x j ∧ 463*256 ≤ x (i+1) ∧ x (i+1) < 479*256 ∧
    ∀ t, i < t → t ≤ j → 469*256 ≤ x (t+1) ∧ x (t+1) < 483*256

private theorem segment (cap : DriftCapAt x a b) (lo : a+1 ≤ p) (mid : p ≤ q)
    (hi : q ≤ b) : x q - x p ≤ 256*((q:Int)-p) := by
  induction mid with
  | refl => omega
  | @step t h ih =>
    change p ≤ t at h
    have := ih (by omega)
    have := cap t (by omega) (by omega)
    rw [Nat.succ_eq_add_one]
    omega

private theorem separated (miss : MissLimits x a b) (len : a+10 ≤ b)
    (cross : b = a+10 → x (a+2)-x (a+1) ≤ 32 → x (a+3)-x (a+2) ≤ 32 →
      x (a+2)/256 = 469) :
    ∃ i j, a+1 ≤ i ∧ i ≤ a+3 ∧ i+7 ≤ j ∧ j < b ∧
      (33 ≤ x (i+1)-x i ∨ (0 < x (i+1)-x i ∧ x (i+1)/256 = 469)) ∧
      0 < x (j+1)-x j := by
  obtain ⟨j,rfl⟩ : ∃ j, b = j+1 := ⟨b-1,by omega⟩
  by_cases last : 0 < x (j+1)-x j
  · by_cases first : 33 ≤ x (a+2)-x (a+1)
    · exact ⟨a+1,j,by omega,by omega,by omega,by omega,.inl first,last⟩
    by_cases second : 33 ≤ x (a+3)-x (a+2)
    · exact ⟨a+2,j,by omega,by omega,by omega,by omega,.inl second,last⟩
    obtain ⟨gain,_,rest⟩ := miss.2 (a+1) (a+2) (by omega) (by omega) (by omega)
      (Int.le_of_not_gt first) (Int.le_of_not_gt second)
    by_cases short : j+1 = a+10
    · exact ⟨a+1,j,by omega,by omega,by omega,by omega,
        .inr ⟨by omega,cross short (by omega) (by omega)⟩,last⟩
    have := rest (a+3) (by omega) (by omega) (by omega) (by omega)
    exact ⟨a+3,j,by omega,by omega,by omega,by omega,.inl (by omega),last⟩
  have rapid (i : Nat) (lo : a+1 ≤ i) (hi : i < j) : 33 ≤ x (i+1)-x i := by
    apply Int.le_of_not_gt
    intro slow
    have := (miss.2 i j lo hi (by omega) (by omega) (by omega)).2.1
    omega
  have := rapid (j-1) (by omega) (by omega)
  exact ⟨a+1,j-1,by omega,by omega,by omega,by omega,
    .inl (rapid _ (by omega) (by omega)),by omega⟩

/-- At the second possible pipe clock, two small advances at the
start of a nine-move drift force the first to enter pixel 469. -/
theorem gateSpan (code : DriftCode rom) (room : Room x n count)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (motion : MotionPrefix x a b) (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (finish : b+21 ≤ n-6) (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (entry : PipeScroll.Entry x a b n) (recovery : PipeScroll.RecoveryWindow rom x b)
    (probes : slip x a b ≤ 223 → ProbeSeries rom x a (a+1))
    (early : n ≤ 576) (clock : (n:Int) = 574 + (x n/256 - 1348))
    (feet : ClearFeet rom) (approach : x (a+1) < 468*256 → Approach rom x a) :
    ∃ i j, GateSpan x a b i j := by
  obtain ⟨miss,_,length⟩ := nextEightWindow code room opening candidate motion
    (by omega) (by omega) finish camera entry recovery probes early clock
  have pipe := room.pipe
  have len : a+10 ≤ b := by omega
  have cap := miss.1
  have near : 467*256+64 ≤ x (a+1) := by
    apply Int.le_of_not_gt
    intro h
    have := ((approach (by omega)).loss code.pair.movement code.pair.wall feet cap
      (by omega)).2.1 h
    omega
  have late : 200 ≤ a := by
    have pre := candidate.2.2.1 s opening
    have hit := candidate.1.1
    unfold lost at pre
    omega
  have budget := pipeBudget room early finish candidate opening camera
  have price := (PipeScroll.limits code.pair.movement room early finish candidate opening budget
    camera (entry.still room early candidate budget) recovery).2.1
  unfold lost at price
  obtain ⟨_,_,_,_,_,_,_,_,v,f,trace,_⟩ := candidate.1
  have gain := (pairedRecovery trace).1
  have cross (short : b = a+10) (one : x (a+2)-x (a+1) ≤ 32)
      (two : x (a+3)-x (a+2) ≤ 32) : x (a+2)/256 = 469 := by
    have := segment cap (p := a+3) (q := b) (by omega) (by omega) (by omega)
    have : 468*256 ≤ x (a+1) := by omega
    omega
  obtain ⟨i,j,lo,front,gap,hi,first,last⟩ := separated miss len cross
  have := segment cap (p := a+1) (q := i+1) (by omega) (by omega) (by omega)
  have := segment cap (p := i+1) (q := b) (by omega) (by omega) (by omega)
  refine ⟨i,j,lo,gap,hi,first,last,by omega,by omega,?_⟩
  intro t l h
  have := segment cap (p := a+1) (q := t+1) (by omega) (by omega) (by omega)
  have := segment cap (p := t+1) (q := b) (by omega) (by omega) (by omega)
  by_cases far : x (a+1) < 468*256
  · have := (approach far).first code.pair.movement code.pair.wall feet far
      (cap _ (by omega) (by omega))
    have : a+2 ≤ i := by
      apply Nat.le_of_not_gt
      intro eq
      rw [show i = a+1 by omega] at first
      omega
    omega
  omega

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.gateSpan
