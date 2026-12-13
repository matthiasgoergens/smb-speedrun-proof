import Speedrun.PipeTail
import Speedrun.RecoveryBand

namespace Speedrun.Warps.Skid.PipeScroll
open Offsets Selector

/-- Only one call is needed when the pipe overshoot pays for
all but 80 subpixels of the missing recovery loss. -/
def probes (endX : Int) : Nat := if 1348*256+544 ≤ endX then 16 else 19

def CallsAt (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int) (f : Nat → Nat) (k : Nat) :=
  ∃ air, SelectedCalls rom x b v f air k

/-- Extra observations concern only the final room clock, small pipe
overshoot and a fast recovery. A single slow move cancels the request. -/
def LateRecoveryWith (x : Nat → Int) (a b n : Nat)
    (observe : (Nat → Int) → (Nat → Nat) → Nat → Prop) :=
  n = 576 → x n < 1348*256+624 →
    (x n < 1348*256+384 → Entry x a b n) ∧
    ∃ v f, Recovery.Trace x b 21 v f ∧
      (6400 ≤ max (v 16) (v 17) →
        (∀ j, 14 ≤ j → j < 20 → PadMotion.threshold j ≤ v j) →
        (∀ j, 14 ≤ j → j < 19 → x (b+j) < x (b+j+1)) →
        observe v f (probes (x n)) ∧
          (x n < 1349*256 → Recovery.Trace x b 24 v f))

abbrev LateRecovery (rom : ROM) (x : Nat → Int) (a b n : Nat) :=
  LateRecoveryWith x a b n (CallsAt rom x b)

abbrev PadRecovery (rom : ROM) (x : Nat → Int) (a b n : Nat) :=
  LateRecoveryWith x a b n (PadMotion.Samples rom x b)

theorem PadRecovery.project (code : PadMotion.Code rom)
    (obs : PadRecovery rom x a b n) : LateRecovery rom x a b n := by
  intro final near
  obtain ⟨entry,v,f,r,fast⟩ := obs final near
  refine ⟨entry,v,f,r,fun high band moving ↦ ?_⟩
  obtain ⟨samples,long⟩ := fast high band moving
  exact ⟨samples.ofBand code (fun i lo hi ↦ band i lo (by omega)) moving (by unfold probes; split <;> decide),long⟩

theorem FullTail.lateRecovery (tail : FullTail rom x a b n) :
    LateRecovery rom x a b n := by
  obtain ⟨entry,v,f,air,r,calls⟩ := tail
  exact fun _ _ ↦ ⟨fun _ ↦ entry,v,f,
    ⟨r.start,fun i h ↦ r.step i (by omega),fun i h ↦ r.move i (by omega)⟩,
    fun _ _ _ ↦ ⟨⟨air,fun j hi take ↦ calls.selected j (by unfold probes at hi; split at hi <;> omega) take⟩,
      fun _ ↦ r⟩⟩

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
  have enough (cost : lost x b + 7520 ≤ lost x (b+21)) : lost x b ≤ 13856 := by
    by_cases near : x n < 1348*256+384
    · have := roomCost near
      omega
    omega
  by_cases high : 6400 ≤ max (v 16) (v 17)
  · by_cases cheap : lost x (b+21) < lost x b + 7520
    · obtain ⟨⟨air,calls⟩,long⟩ := fast high (PadMotion.extendedBand r cheap) (PadMotion.progress r cheap)
      unfold probes at calls
      split at calls
      · have := sixteenPrice r (calls.sixteen code r (by decide) (by decide)).1
        omega
      have cost := calls.price (k := 6) code r (by decide) (by decide)
      rw [show lateCost 6 = 1056 by decide,show 15+6 = 21 by decide] at cost
      by_cases near : x n < 1348*256+384
      · have := roomCost near
        by_cases first : x n < 1349*256
        · have := calls.price (k := 9) code (long first) (by decide) (by decide)
          rw [show lateCost 9 = 1200 by decide,show 15+9 = 24 by decide] at this
          omega
        omega
      omega
    exact enough (by omega)
  have := cappedPrice r (by omega) (by omega)
  exact enough (by omega)

#print axioms PadRecovery.project
#print axioms LateRecovery.price
end Speedrun.Warps.Skid.PipeScroll
