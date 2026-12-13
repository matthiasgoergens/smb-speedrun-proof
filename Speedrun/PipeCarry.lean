import Speedrun.InterruptedRooms
import Speedrun.PipeWindow

namespace Speedrun.Warps.Skid
open Offsets

/-- Camera origin on entry and after eight pipe updates. Assume the
lead bound applies at entry, and a positive final pixel step keeps
scrolling at least one pixel per update until the eighth check. -/
structure PipeCarry (rom : Selector.ROM) (x : Nat → Int) (a b n : Nat)
    (edge : Nat → Nat) : Prop where
  entry : x n / 256 ≤ (edge 0 : Int) + 111 + x (b+15)/256 - x (a+1)/256
  scroll : x (n-1)/256 < x n/256 → ∀ i < 8, edge i < edge (i+1)
  retained : PipeWindow.Retained rom (edge 8)

theorem carryLimit (candidate : FourTwo.Contender x a b) (budget : PipeBudget x a b n)
    (short : n ≤ 576) (pipe : 1348*256 ≤ x n)
    (entry : x n / 256 ≤ e + 111 + x (b+15)/256 - x (a+1)/256) :
    1209 ≤ e := by
  obtain ⟨_,pushes,_,_,_,_,_,_,v,f,trace,_⟩ := candidate.1
  have gain := (pairedRecovery trace).1
  unfold PipeBudget slip at budget
  omega

/-- At most seven pixels remain before the parser changes destination. -/
theorem stationaryEntry (code : PipeWindow.Crosses rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (budget : PipeBudget x a b n)
    (carry : PipeCarry rom x a b n edge) : x n / 256 ≤ x (n-1) / 256 := by
  apply Int.le_of_not_gt
  intro h
  have first := carryLimit candidate budget short room.pipe carry.entry
  have slope := carry.scroll (by omega)
  have dist (i : Nat) (hi : i ≤ 8) : edge 0 + i ≤ edge i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have := ih (by omega)
      have := slope i (by omega)
      omega
  have := dist 8 (by decide)
  have := PipeWindow.bound code carry.retained
  omega

/-- Charge only five braking moves, leaving the position
before the final input explicit. -/
theorem carryBudget (room : FreezeSearch.Room x n count)
    (finish : b+21 ≤ n-6) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) :
    384*((b : Int)-a-1) + slip x a b + (x (n-1) - 1348*256) +
      640*(576 - (n : Int)) ≤ 5808 := by
  have first := candidate.2.2.1 s opening
  obtain ⟨hit,pushes,_,_,_,_,_,_,v,f,trace,_⟩ := candidate.1
  have loss := (pairedRecovery trace).2
  have five : Window x (n-6) 5 stop := fun i h => room.brake i (by omega)
  have brake := charge five
  have := room.room
  rw [show deficit stop 5 = 1536 by decide, show n-6+5 = n-1 by omega] at brake
  have tail := mono room.cap finish (by omega)
  unfold lost at first loss brake tail
  unfold slip
  omega

/-- A faster run has to pay for reaching the pipe pixel before
the last step if the post-entry scroll and parser checks apply. -/
def PipeDeadline (rom : Selector.ROM) (x : Nat → Int) (a b n : Nat) :=
  let cost := 384*((b : Int)-a-1) + slip x a b + 640*(576 - (n : Int))
  cost + (x (n-1) - 1348*256) ≤ 5808 ∧
  ∀ edge, PipeWindow.Crosses rom → PipeCarry rom x a b n edge →
    x n / 256 ≤ x (n-1) / 256 ∧ cost + 256*(x n / 256 - 1348) ≤ 5808

theorem pipeDeadline (rom : Selector.ROM) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (finish : b+21 ≤ n-6) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (budget : PipeBudget x a b n) :
    PipeDeadline rom x a b n := by
  have price := carryBudget room finish candidate opening
  unfold PipeDeadline
  refine ⟨by omega,?_⟩
  intro edge code carry
  have still := stationaryEntry code room short candidate budget carry
  exact ⟨still,by omega⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.pipeDeadline
