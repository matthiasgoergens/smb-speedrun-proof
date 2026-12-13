import Speedrun.WallSchedule

namespace Speedrun.Warps.Skid
open Selector Offsets

private theorem lateCalls (seq : Sequence rom x b v f air) :
    TailCalls rom x (b+2) (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) (fun i ↦ air (2+i)) := by
  intro i lo hi
  rw [Nat.add_assoc b 2 i]
  obtain ⟨s,reg,g,pad,buttons,ready,speed,face,_,rest⟩ := seq.calls (2+i) (by omega)
  exact ⟨s,reg,g,pad,buttons,ready,speed,face,by omega,rest⟩

/-- A second reset leaves thirteen moves before the camera test.
Ten drift ticks would miss even with the best impact fraction.
Twelve would use too much time on the way to the pipe. -/
theorem secondReset (code : MotionCode rom) (wall : ImpedeBlock rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576) (endpt : b+26 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (seq : Sequence rom x b v f air) (brake : BrakeEvidence rom x n) (reset : v 2 ≤ 255) :
    b = a+12 ∧ slip x a b ≤ 176 ∧ slip x a b - 144 ≤ x (b+2) - x b ∧
      512 ≤ v 3 ∧ f 3 ≠ 1 := by
  have r := seq.trace code wall
  have shifted : Recovery.Trace x (b+2) 24 (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) := by
    refine ⟨reset,fun i hi ↦ r.step (2+i) (by omega),?_⟩
    intro i hi
    rw [Nat.add_assoc b 2 i]
    exact r.move (2+i) (by omega)
  have first : x (b+1) - x b ≤ 32 := by
    have := r.start
    have := (r.step 0 (by decide)).gain
    have := r.move 0 (by decide)
    simp only [Nat.reduceAdd,Nat.add_zero] at *
    omega
  have second : x (b+2) - x (b+1) ≤ 0 := by
    have h : x (b+2) - x (b+1) ≤ max 0 (16*(v 2/256)) := r.move 1 (by decide)
    omega
  have lead := charge (recovery_window shifted (k := 13) (by decide) (by decide))
  rw [show deficit Recovery.limit 13 = 5792 by decide +kernel,
      show b+2+13=b+15 by omega] at lead
  have calls := lateCalls seq
  have post := (budget24 (b := b+2) code room short (by omega)).2 brake
  have price := (tailPrice code shifted calls).1
  have pre := candidate.2.2.1 s opening
  obtain ⟨hit,pushes,duration,_,_,_,rise,_⟩ := candidate.1
  have tight : lost x (b+2) + 7696 ≥ lost x (b+2+24) := by
    unfold lost at *
    omega
  have fast : 512 ≤ v 3 ∧ f 3 ≠ 1 := by
    by_cases fail : 512 ≤ v 3 ∧ f 3 ≠ 1
    · exact fail
    have slow : 512 ≤ v 3 → f 3 = 1 := by omega
    have turn := ((seq.calls 3 (by decide)).details code).1
    have maxSpeed : v 3 ≤ 711 := by
      have h : v 3 ≤ max (v 2) 0 + 456 := (r.step 2 (by decide)).gain
      omega
    have small : Recovery.Trace x (b+2) 21 (fun i ↦ v (2+i)) (fun i ↦ f (2+i)) :=
      ⟨shifted.start,fun i hi ↦ shifted.step i (by omega),fun i hi ↦ shifted.move i (by omega)⟩
    have flip : 512 ≤ v 3 → f 3 = 1 → f 4 ≠ 1 → v 4 ≤ 255 :=
      fun h ↦ turn (by omega) (by omega)
    have low := (slowRelease small flip slow).1
    have tail := (tailLoss code shifted calls).1
    unfold lost at tight tail
    omega
  unfold lost at *
  unfold slip
  exact ⟨by omega,by omega,by omega,fast⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.secondReset
