import Speedrun.PushWindow

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- For two descending probes in the same eleven-pixel band it
suffices to check gravity and their endpoint heights. No restriction
on which intervening calls advance, stall or reverse. -/
def SameBand (first last : Nat) :=
  ∃ (y v : Nat → Int) (g : Int), 96 ≤ g ∧ 0 ≤ v first ∧
    (135 ≤ g ∨ 114 < v first) ∧ y last - y first < 2816 ∧
    ∀ t, first ≤ t → t < last →
      y t + v t ≤ y (t+1) ∧ min 1024 (v t + g) ≤ v (t+1)

theorem SameBand.span (band : SameBand first last) : last < first+7 := by
  obtain ⟨y,v,g,rate,down,fast,dist,fall⟩ := band
  apply Nat.lt_of_not_ge
  intro gap
  have := bandSpan first last gap rate down dist fall
  omega

/-- The last push ends at b. No collision classification is needed
before the first push, or inside the window. -/
def ShortPush (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
  (∀ i, a+1 ≤ i → i < b → x (i+1)-x i ≤ 256) ∧
  (∃ q, a+1+q < b ∧ RunUp rom x a q ∧ b ≤ a+1+q+7) ∧
  ∃ v f air, Recovery.Trace x b 24 v f ∧ TailCalls rom x b v f air ∧
    (TopContact rom (x (b+2)) (v 2) ∨ FeetContact rom (x (b+2)) (v 2))

theorem ShortPush.excluded (code : PairCode rom) (side : TopCode rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (cover : ShortPush rom x a b) : False := by
  obtain ⟨left,right,cap,⟨q,time,path,span⟩,v,f,air,trace,calls,hit⟩ := cover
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

#print axioms SameBand.span
#print axioms ShortPush.excluded

end Speedrun.Warps.Skid
