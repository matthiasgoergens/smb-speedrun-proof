import Speedrun.DeepPrice
import Speedrun.ShiftPair
import Speedrun.WideLanding
import Speedrun.SecondSpan

namespace Speedrun.Warps.WorldStore
open Skid FreezeSearch Offsets

/-- On a qualifying pair one can check the first flight, the last
move after a restart, or a landing anywhere in the first nine moves. -/
def PairCheck (rom : Selector.ROM) (x : Nat → Int) (a b : Nat) :=
  slip x a b ≤ 511 → (∃ i, DeepPair x a b i) →
    (∃ i, DeepPair x a b i ∧
      (SpanFlight rom x a i ∨ RestartEnd rom x a b (i+7) 6)) ∨
    WideLanding rom x a b ∨ (slip x a b ≤ 463 ∧ EarlyLanding rom x a b)

theorem PairCheck.excluded (code : DriftCode rom) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x a b)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1)<469*256)
    (check : PairCheck rom x a b) (loss : slip x a b ≤ 511)
    (found : ∃ i, DeepPair x a b i) : False := by
  have time := (Skid.shortlist candidate opening).1
  rcases check loss found with ⟨i,⟨_,_,_,_,_,gate⟩,flight | last⟩ | wide | ⟨cost,side⟩
  · exact Spanned.excluded code start opening candidate ⟨i,i+7,gate.1,flight⟩
  · exact RestartEnd.excluded code gate (by rw [show i+7-i-1 = 6 by omega]; exact last)
  · exact wide.excluded code left right loss (by omega)
  exact (side.project code left right cost (by omega)).excluded code

/-- The shortest drift ends at the second advance. Its last move
may gain only 49 subpixels, so use the release branch of RestartGate. -/
def EightOnly (rom : Selector.ROM) (x : Nat → Int) (n a b : Nat) :=
  x n/256 = 1348 → b = a+9 → 200 ≤ a → a ≤ 203 →
    468*256+48 ≤ x (a+1) → 476*256+48 ≤ x b → x b < 477*256 →
    slip x a b ≤ 207 → RestartGate x a b (a+1) (a+1+7) →
    ProbeSeries rom x a (a+1) ∨ SpanFlight rom x a (a+1) ∨
      RestartEnd rom x a b (a+1+7) 6 ∨ EarlyLanding rom x a b

/-- The remaining impact and release times are relative to the start
of the main room. All horizontal positions are in 1/256 pixel units. -/
def Shallow (x : Nat → Int) (n a b : Nat) :=
  let h := x n/256-1348
  let k := (b:Int)-a-1
  199 ≤ a ∧ 9+h ≤ k ∧ 384 ≤ slip x a b ∧ slip x a b ≤ 975 ∧
    (474+h)*256+48 ≤ x b ∧
    ((n = 575 ∧ h = 0 ∧ b ≤ 211 ∧ x b < 477*256) ∨
     (n = 576 ∧ h = 1 ∧ b ≤ 212 ∧ x b < 478*256) ∨
     (n = 576 ∧ h = 0 ∧ b ≤ 213 ∧ x b < 479*256)) ∧
    (512 ≤ slip x a b ∨ x b < (467+k)*256 ∨ k = 9)

theorem shallowRelease (code : DriftCode rom) (feet : ClearFeet rom)
    (room : Room x n count) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x a b) (motion : MotionPrefix x a b)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (budget : PipeBudget x a b n) (short : n ≤ 576)
    (late : 575 + (x n/256-1348) ≤ (n:Int))
    (left : 466*256 ≤ x (a+1)) (right : x (a+1)<469*256)
    (approach : x (a+1)<468*256 → Approach rom x a)
    (tail : PipeScroll.FullTail rom x a b n)
    (probes : EightOnly rom x n a b)
    (check : PairCheck rom x a b) : Shallow x n a b := by
  have reject := check.excluded code room.start opening candidate left right
  have bound (p : Int) (cut : p = 479 ∨ (p = 478 ∧ (n ≤ 575 ∨ 1349 ≤ x n/256)) ∨
      (p = 477 ∧ n ≤ 575)) : x b < p*256 := by
    apply Int.lt_of_not_ge
    intro far
    obtain ⟨found,cost,_⟩ := deepPrice code room opening candidate motion left right cut far
      budget short feet approach tail
    exact reject cost found
  have early := (schedule candidate opening).2.2 left right
  have start := room.start
  have pipe := room.pipe
  have travel := mono room.cap (Nat.zero_le n) (Nat.le_refl n)
  have price := tail.price code.pair.movement room short candidate budget (by unfold lost at travel; omega)
  have first := candidate.2.2.1 s opening
  obtain ⟨hit,_,_,_,_,_,_,_,v,f,trace,_⟩ := candidate.1
  have gain := (pairedRecovery trace).1
  unfold lost at first price
  have drift := candidate.1.2.1
  have long : a+10 ≤ b := by
    apply Nat.le_of_not_gt
    intro shortDrift
    have cheap : slip x a b ≤ 207 := by unfold slip; omega
    have time := (Skid.shortlist candidate opening).1
    obtain ⟨w,g,slow,steps⟩ := id motion
    rw [show min b (a+17) = b by omega] at steps
    have cap := steps.looseCap slow (by omega) (by omega) (by unfold slip at cheap; omega)
    have aligned : 468*256 ≤ x (a+1) := by
      apply Int.le_of_not_gt
      intro low
      have := ((approach low).loss code.pair.movement code.pair.wall feet cap (by omega)).1 low
      omega
    have gate : RestartGate x a b (a+1) (a+1+7) := by
      have quiet : ¬ FastFour x w (a+1) b := by
        intro fast
        have := steps.fastCost slow (by omega) fast
        unfold slip at cheap
        omega
      have := steps.interval slow (by omega) quiet (by omega : a+1 ≤ a+1+1)
        (by omega) (Nat.le_refl _)
      have := steps.interval slow (by omega) quiet (Nat.le_refl _)
        (by omega : a+1 ≤ a+1+7) (by omega)
      have := cap (a+1) (by omega) (by omega)
      unfold RestartGate GateSpan
      rw [show a+1+7+1=b by omega]
      refine ⟨⟨by omega,by omega,by omega,.inl (by omega),by omega,by omega,by omega,?_⟩,
        by omega,by omega,by omega,by omega,.inr (by omega)⟩
      intro t lt le
      have := steps.interval slow (by omega) quiet (by omega : a+1 ≤ t+1) (by omega) (Nat.le_refl _)
      have := steps.interval slow (by omega) quiet (Nat.le_refl _) (by omega : a+1 ≤ t+1) (by omega)
      omega
    rcases probes (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) cheap gate with series | flight | last | side
    · have := noTightStart code room.start opening candidate motion (by omega) (by omega) series
      omega
    · exact Spanned.excluded code room.start opening candidate ⟨_,_,gate.1,flight⟩
    · exact RestartEnd.excluded code gate (by rw [show a+1+7-(a+1)-1 = 6 by omega]; exact last)
    exact (side.project code left right (by omega) (by omega)).excluded code
  have high : 384 ≤ slip x a b := by
    apply Int.le_of_not_gt
    intro cheap
    exact reject (by omega) (shiftPair code feet opening candidate motion right approach
      (by omega) (by omega))
  have len : 9+(x n/256-1348) ≤ (b:Int)-a-1 := by unfold slip at high; omega
  unfold Shallow
  dsimp only
  refine ⟨early.1,len,high,?_,by omega,?_,?_⟩
  · unfold slip
    by_cases k : (b:Int)-a-1 ≤ 11 <;> omega
  · by_cases last : n = 576
    · by_cases high : 1349 ≤ x n/256
      · have := bound 478 (.inr (.inl ⟨rfl,.inr high⟩))
        omega
      have := bound 479 (.inl rfl)
      omega
    have := bound 477 (.inr (.inr ⟨rfl,by omega⟩))
    omega
  apply Classical.byContradiction
  intro miss
  unfold slip at miss
  exact reject (by unfold slip; omega) (deepGate candidate opening motion right
    (by unfold slip; omega) (by unfold slip; omega) (by unfold slip; omega))

#print axioms shallowRelease
end Speedrun.Warps.WorldStore
