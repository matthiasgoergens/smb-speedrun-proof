import Speedrun.RetreatGains
import Speedrun.SideRetreat

namespace Speedrun.Warps.Skid
open Selector Offsets

structure MissWindow (x v : Nat → Int) (a b n d i : Nat) : Prop where
  impact : a = 200
  release : b = 212
  finish : n = 576
  enter : 1348 ≤ x n/256 ∧ x n/256 ≤ 1349
  start : 119968 ≤ x (a+1) ∧ x (a+1) ≤ 120063
  stop : 122112 ≤ x b ∧ x b ≤ 122207
  loss : 672 ≤ slip x a b ∧ slip x a b ≤ 767
  pair : x (i+1)-x i ≤ 64 ∧ x (d+1)-x d + (x (i+1)-x i) ≤ -160
  others : ∀ t, a+1 ≤ t → t < b → t ≠ d → t ≠ i →
    LargeReset x v t ∧ 928 - slip x a b ≤ x (t+1)-x t
  extra : x n/256 = 1349 → 122160 ≤ x b ∧ slip x a b ≤ 719

theorem BackMove.window (motion : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (candidate : FourTwo.Contender x a b) (budget : PipeBudget x a b n)
    (opening : Drop.Opening x s) (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (far : 477*256 ≤ x b) (tail : PipeScroll.FullTail rom x a b n)
    (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (lo : a+1 ≤ d) (hi : d < b) (back : BackMove x v d)
    (miss : Miss x v (a+1) b d i) : MissWindow x v a b n d i := by
  obtain ⟨limit,late⟩ := tail.deep motion room short candidate budget opening left right far
  have time : b-(a+1) ≤ 15 := by have := (shortlist candidate opening).1; omega
  have clock : 384*((b:Int)-a-1) + slip x a b ≤ 6048 := by
    have := (schedule candidate opening).2.1
    unfold slip
    omega
  have loss := (back.pattern steps start time limit clock lo hi miss).1
  obtain ⟨small,pair,others⟩ := back.progress steps start time limit clock lo hi miss
  obtain ⟨one,two,three⟩ := late (by omega)
  have pipe := room.pipe
  refine ⟨one,by omega,two,by omega,?_,?_,⟨loss,limit⟩,⟨small,pair⟩,others,?_⟩
  · unfold slip at loss three
    omega
  · unfold slip at loss three
    omega
  intro extra
  obtain ⟨_,_,_,_,_,_,_,_,_,_,trace,_⟩ := candidate.1
  have := (pairedRecovery trace).1
  unfold slip at loss three ⊢
  omega

/-- The recovery contact can be on either of the first two moves.
The speed observation and contact must refer to the same move. -/
def RecoveryContact (rom : ROM) (x : Nat → Int) (b : Nat) :=
  ∃ v f j, Recovery.Trace x b 21 v f ∧ (j = 1 ∨ j = 2) ∧
    (TopContact rom (x (b+j)) (v j) ∨ FeetContact rom (x (b+j)) (v j))

theorem MissWindow.clear (code : PairCode rom) (side : TopCode rom)
    (candidate : FourTwo.Contender x a b) (win : MissWindow x u a b n d i)
    (contact : RecoveryContact rom x b) : False := by
  obtain ⟨v,f,j,trace,choice,hit⟩ := contact
  have beginPos := win.start
  have stop := win.stop
  have lead := candidate.1.2.2.2.2.2.2.1
  have later := remaining trace (j:=j) (by omega)
  have fast : 256 ≤ v j ∧ x (b+j) < 478*256 := by
    rcases choice with rfl | rfl
    · have speed := (trace.step 0 (by decide)).gain
      have start := trace.start
      have move := trace.move 0 (by decide)
      simp only [Nat.zero_add,Nat.add_zero] at speed move
      have := FreezeSearch.delayed trace
      omega
    have early := charge (recovery_window trace (k:=2) (by decide) (by decide))
    rw [show deficit Recovery.limit 2 = 1184 by decide] at early
    unfold lost at early
    exact ⟨secondSpeedOfGain candidate trace (by omega),by omega⟩
  rcases hit with top | feet
  · have := top.slow side code.wall (by omega) fast.2
    omega
  have := feet.slow code.direction code.foot code.probe code.scroll code.head code.bump
    code.wall (by omega) (by omega)
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BackMove.window
#print axioms Speedrun.Warps.Skid.MissWindow.clear
