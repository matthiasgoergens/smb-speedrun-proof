import Speedrun.PipeTail

namespace Speedrun.Warps.Skid.PipeScroll
open Offsets Selector

/-- The candidate already includes 21 recovery moves. Ask for additional
observations only on the final room clock with little pipe overshoot.
The recovery may stay under the walking cap without any detailed calls. -/
def LateRecovery (rom : ROM) (x : Nat → Int) (a b n : Nat) :=
  n = 576 → x n < 1348*256+624 →
    (x n < 1348*256+384 → Entry x a b n) ∧
    ∃ v f, Recovery.Trace x b 21 v f ∧
      (6400 ≤ max (v 16) (v 17) →
        ∃ air, TailCalls rom x b v f air ∧
          (x n < 1349*256 → Recovery.Trace x b 24 v f))

theorem FullTail.lateRecovery (tail : FullTail rom x a b n) :
    LateRecovery rom x a b n := by
  obtain ⟨entry,v,f,air,r,calls⟩ := tail
  exact fun _ _ ↦ ⟨fun _ ↦ entry,v,f,
    ⟨r.start,fun i h ↦ r.step i (by omega),fun i h ↦ r.move i (by omega)⟩,
    fun _ ↦ ⟨air,calls,fun _ ↦ r⟩⟩

theorem LateRecovery.price (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (candidate : FourTwo.Contender x a b) (budget : PipeBudget x a b n)
    (finish : b+24 ≤ n-6) (check : LateRecovery rom x a b n) :
    lost x b ≤ 13856 := by
  have pipe := room.pipe
  have size := room.room
  have rest := mono room.cap finish (by omega)
  have pre := mono room.cap (by omega : b+21 ≤ b+24) (by omega)
  have stopCost := charge room.brake
  rw [show deficit stop 6 = 1936 by decide,show n-6+6=n by omega] at stopCost
  have base : lost x b + 7136 ≤ lost x (b+21) := by
    obtain ⟨_,_,_,_,_,_,_,_,v,f,r,_⟩ := candidate.1
    exact (pairedRecovery r).2
  have last : lost x n = 640*(n:Int) - x n := rfl
  by_cases far : n < 576 ∨ 1348*256+624 ≤ x n
  · omega
  obtain ⟨entry,v,f,r,fast⟩ := check (by omega) (by omega)
  have roomCost (near : x n < 1348*256+384) :
      lost x (b+24) + 256*(x n/256-1348) ≤ 21376 := by
    have still := (entry near).still room short candidate budget
    have five : Window x (n-6) 5 stop := fun i h ↦ room.brake i (by omega)
    have brake := charge five
    rw [show deficit stop 5 = 1536 by decide,show n-6+5=n-1 by omega] at brake
    unfold lost at brake rest ⊢
    omega
  by_cases high : 6400 ≤ max (v 16) (v 17)
  · obtain ⟨air,calls,long⟩ := fast high
    have cost := tailPrice21 code r calls
    by_cases near : x n < 1348*256+384
    · have := roomCost near
      by_cases first : x n < 1349*256
      · have := (tailPrice code (long first) calls).1
        omega
      omega
    omega
  have := cappedPrice r (by omega) (by omega)
  by_cases near : x n < 1348*256+384
  · have := roomCost near
    omega
  omega

#print axioms LateRecovery.price
end Speedrun.Warps.Skid.PipeScroll
