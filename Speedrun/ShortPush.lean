import Speedrun.PushWindow
import Speedrun.DriftChain

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- The last push ends at b. No collision classification is needed
before the first push, or inside the window. -/
def ShortPush (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
  DriftEvidence rom x a b ∧
  (∃ q, a+1+q < b ∧ RunUp rom x a q ∧ b ≤ a+1+q+7) ∧
  ∃ v f air, Recovery.Trace x b 24 v f ∧ TailCalls rom x b v f air ∧
    (TopContact rom (x (b+2)) (v 2) ∨ FeetContact rom (x (b+2)) (v 2))

theorem ShortPush.excluded (code : PairCode rom) (side : TopCode rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (cover : ShortPush rom x a b) : False := by
  obtain ⟨left,right,cap,⟨q,time,path,span⟩,v,f,air,trace,calls,hit⟩ := cover
  have cap := cap.limit code.movement code.wall candidate opening
  have early := ((schedule candidate opening).2.2 left right).2.2.2.1
  have deadline := (tailDeadline code.movement room short early trace calls).1
  have near := path.short code.movement cap candidate opening right (by omega) (by omega) span
  have recovery : Recovery.Trace x b 21 v f :=
    ⟨trace.start,fun i h => trace.step i (by omega),fun i h => trace.move i (by omega)⟩
  obtain ⟨low,high,fast⟩ := secondByTrace candidate left recovery near
  rcases hit with top | foot
  · have := top.slow side code.wall low high
    omega
  have := foot.slow code.direction code.foot code.probe code.scroll code.head code.bump
    code.wall low (by omega)
  omega

/-- A remaining same-band descent must start slowly. At nine
updates it must also traverse almost the entire eleven-pixel band. -/
theorem remainingDescent (remaining : ¬ ShortPush rom x a b)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1)-x i ≤ 256)
    (path : RunUp rom x a q) (time : a+1+q < b)
    (trace : Recovery.Trace x b 24 v f) (calls : TailCalls rom x b v f air)
    (hit : TopContact rom (x (b+2)) (v 2) ∨ FeetContact rom (x (b+2)) (v 2))
    (y speed : Nat → Int) (g : Int) (rate : 96 ≤ g)
    (down : 0 ≤ speed (a+1+q)) (dist : y (b-1) - y (a+1+q) < 2816)
    (fall : ∀ t, a+1+q ≤ t → t < b-1 →
      y t + speed t ≤ y (t+1) ∧ min 1024 (speed t + g) ≤ speed (t+1)) :
    let first := a+1+q
    first+8 ≤ b ∧ b ≤ first+9 ∧ g < 135 ∧ speed first ≤ 114 ∧
      (b = first+9 → g ≤ 100 ∧ speed first ≤ 15 ∧
        2688 + 8*speed first ≤ y (b-1) - y first) := by
  have long : a+1+q+7 < b := by
    apply Nat.lt_of_not_ge
    intro span
    exact remaining ⟨left,right,.inl cap,⟨q,time,path,span⟩,v,f,air,trace,calls,hit⟩
  obtain ⟨len,gravity,slow,nine⟩ := bandSpan (a+1+q) (b-1) (by omega) rate down dist fall
  exact ⟨by omega,by omega,gravity,slow,fun _ => nine (by omega)⟩

#print axioms remainingDescent
#print axioms ShortPush.excluded

end Speedrun.Warps.Skid
