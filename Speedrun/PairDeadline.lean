import Speedrun.RapidReset

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- The camera needs 192 fractional units even with eleven full
pushes. At minimum opening loss the fraction is only 16 or 144.
Losing another 16 units still cannot put it in the required range. -/
theorem isolatedDeadline (code : MotionCode rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (r : Recovery.Trace x b 21 v f) (calls : Calls rom x b v f air 10)
    (start : 0 ≤ v 0) (none : ∀ i, 1 ≤ i → i ≤ 9 → ¬ AirPair v f air i) :
    b = a+12 ∧ 192 + slip x a b ≤ x (a+1)%256 ∧ slip x a b ≤ 63 ∧
    21393 + slip x a b ≤ lost x (b+21) := by
  obtain ⟨gain,cost⟩ := isolatedCost21 code r calls start none
  have pre := candidate.2.2.1 s opening
  have budget := candidate.2.1
  obtain ⟨hit,cap,_,_,_,_,camera,_⟩ := candidate.1
  unfold lost at pre budget cost
  have time : b = a+12 := by omega
  have residue : 192 + slip x a b ≤ x (a+1)%256 := by unfold slip; omega
  have paid : 8449 ≤ lost x (a+1) := by
    unfold slip at residue
    unfold lost
    omega
  unfold lost at paid ⊢
  unfold slip at residue ⊢
  omega

/-- The stationary pipe pixel leaves 21,376 units before braking.
The first fast pair is therefore unavoidable anywhere in the room. -/
theorem airPair21 (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (finish : b+21 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (r : Recovery.Trace x b 21 v f) (calls : Calls rom x b v f air 10)
    (start : 0 ≤ v 0) (still : x n/256 ≤ x (n-1)/256) :
    ∃ i, 1 ≤ i ∧ i ≤ 9 ∧ AirPair v f air i := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨_,_,_,loss⟩ := isolatedDeadline code candidate opening r calls start
    (fun i lo hi pair ↦ bad ⟨i,lo,hi,pair⟩)
  have cap := candidate.1.2.1
  have five : Window x (n-6) 5 stop := fun i h ↦ room.brake i (by omega)
  have brake := charge five
  have := room.room
  rw [show deficit stop 5 = 1536 by decide, show n-6+5 = n-1 by omega] at brake
  have tail := mono room.cap finish (by omega)
  have pipe := room.pipe
  unfold slip lost at loss
  unfold lost at brake tail
  omega

/-- Only one of these observations is needed at the first pair. -/
def PairObservation (rom : ROM) (x : Nat → Int) (b : Nat) (v : Nat → Int) (i : Nat) :=
  PairContact rom x b v i ∨ LowerPair rom x b v i ∨
    FeetContact rom (x (b+i+1)) (v (i+1)) ∨
    ∃ j, (j = i ∨ j = i+1) ∧ x (b+j) < 478*256 ∧ TopContact rom (x (b+j)) (v j)

theorem AirPair.misses (code : PairCode rom) (side : TopCode rom)
    (brick : LowerHeadCode rom) (pair : AirPair v f air i)
    (bounds : ∀ j ≤ i+1, 474*256 ≤ x (b+j) ∧ x (b+j) < 488*256) :
    ¬ PairObservation rom x b v i := by
  have miss := pair.escapes code bounds
  rintro (contact | lower | foot | ⟨j,which,high,top⟩)
  · exact miss contact
  · exact miss (lower.contact code brick)
  · have range := bounds (i+1) (by omega)
    rw [← Nat.add_assoc] at range
    have := foot.slow code.direction code.foot code.probe code.scroll code.head code.bump
      code.wall range.1 range.2
    obtain ⟨_,_,_,_,_,speed⟩ := pair
    omega
  have := top.slow side code.wall (bounds j (by omega)).1 high
  obtain ⟨_,_,_,_,one,two⟩ := pair
  rcases which with rfl | rfl <;> omega

/-- A stationary pipe pixel, two additional recovery steps or
drift contacts only for eleven nearly full pushes. -/
def PairTiming (rom : ROM) (x : Nat → Int) (a b n : Nat) (v : Nat → Int) (f : Nat → Nat) :=
  PipeScroll.Entry x a b n ∨ Recovery.Trace x b 23 v f ∨
    (b = a+12 → slip x a b ≤ 63 → RapidEvidence rom x a b)

/-- No requirement on contacts outside the first qualifying pair. -/
def PairTrace (rom : ROM) (x : Nat → Int) (a b n : Nat) :=
  466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
  ∃ v f air, Recovery.Trace x b 21 v f ∧ Calls rom x b v f air 10 ∧ 0 ≤ v 0 ∧
    PairTiming rom x a b n v f ∧
    ∀ i, 1 ≤ i → i ≤ 9 → AirPair v f air i →
      (∀ t, 1 ≤ t → t < i → ¬ AirPair v f air t) →
      (∀ j ≤ i+1, 474*256 ≤ x (b+j) ∧ x (b+j) < 488*256) →
      PairObservation rom x b v i

theorem PairCoverage.toTrace (path : PairCoverage rom x a b) : PairTrace rom x a b n := by
  obtain ⟨left,right,v,f,air,r,calls,start,check⟩ := path
  have short : Recovery.Trace x b 21 v f :=
    ⟨r.start,fun j h ↦ r.step j (by omega),fun j h ↦ r.move j (by omega)⟩
  exact ⟨left,right,v,f,air,short,calls,start,.inr (.inl r),
    fun i lo hi fast _ bounds ↦ .inl (check i lo hi fast bounds)⟩

theorem PairTrace.excluded (code : PairCode rom) (side : TopCode rom)
    (brick : LowerHeadCode rom) (loop : Side.Code rom) (column : ColumnCode rom)
    (gate : FootGate rom) (gravity : PlayerGravity rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576) (finish : b+21 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (budget : PipeBudget x a b n) (path : PairTrace rom x a b n) : False := by
  obtain ⟨left,right,v,f,air,r,calls,start,extra,check⟩ := path
  have pair : ∃ i, 1 ≤ i ∧ i ≤ 9 ∧ AirPair v f air i := by
    rcases extra with entry | longer | quick
    · exact airPair21 code.movement room short finish candidate opening r calls start
        (entry.still room short candidate budget)
    · have sched := (schedule candidate opening).2.2 left right
      have := roomForTail room opening (b := b) (by omega) (.inl (by omega))
      exact airPair23 code.movement room short (by omega) candidate opening longer calls start
    apply Classical.byContradiction
    intro bad
    obtain ⟨time,_,loss,_⟩ := isolatedDeadline code.movement candidate opening r calls start
      (fun i l h p ↦ bad ⟨i,l,h,p⟩)
    exact (quick time loss).blocked code loop column gate gravity candidate opening
      (by omega) right (by omega) (by omega)
  obtain ⟨i,l,h,fast,first,bounds⟩ :=
    firstPairInWall code.movement candidate opening left right r calls start pair
  exact fast.misses code side brick bounds (check i l h fast first bounds)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.airPair21
#print axioms Speedrun.Warps.Skid.PairTrace.excluded
