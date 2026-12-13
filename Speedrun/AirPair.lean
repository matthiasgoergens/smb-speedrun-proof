import Speedrun.WallSchedule
import Speedrun.SkidJump

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- Two consecutive air movements, both finishing with positive
speed byte and facing away from Right. Index i counts movements
already completed at the start of the second call. -/
def AirPair (v : Nat → Int) (f : Nat → Nat) (air : Nat → Bool) (i : Nat) :=
  air (i-1) = true ∧ air i = true ∧ f i ≠ 1 ∧ f (i+1) ≠ 1 ∧
  295 + 228*(i : Int) < v i ∧ 483 + 228*((i : Int)+1) < v (i+1)

/-- Without two successive fast air calls, every two steps facing
away can gain at most one double acceleration above the envelope.
Facing Right buys one extra double acceleration on the switch. -/
private theorem isolated (code : MotionCode rom) (r : Recovery.Trace x b n v f) (len : 21 ≤ n)
    (calls : Calls rom x b v f air 10) (start : 0 ≤ v 0)
    (i : Nat) (none : ∀ j, 1 ≤ j → j < i → ¬ AirPair v f air j) (lo : 1 ≤ i) (hi : i ≤ 10) :
    v i ≤ 711 + 228*(i : Int) ∧
    (f i ≠ 1 → v i ≤ 483 + 228*(i : Int) ∧
      (air (i-1) = false → v i ≤ 255 + 228*(i : Int))) := by
  induction lo with
  | refl =>
    have := r.start
    have gain : v 1 ≤ max (v 0) 0 + 456 := (r.step 0 (by omega)).gain
    have ground := (Call.bounds code (calls 0 (by decide))).2.2.1
    simp only [Nat.reduceSub,Nat.reduceAdd] at *
    exact ⟨by omega,fun _ ↦ ⟨by omega,fun h ↦ by
      have := ground (.inl h) trivial start (by omega)
      omega⟩⟩
  | @step i lo ih =>
    change 1 ≤ i at lo
    rw [Nat.succ_eq_add_one]
    obtain ⟨upper,away⟩ := ih (fun j l h ↦ none j l (by omega)) (by omega)
    have step := r.step i (by omega)
    have gain := step.gain
    have small : v i < 2816 := by omega
    have right := step.right
    have turn := step.turn
    have data := Call.details code (calls i (by omega))
    constructor
    · by_cases face : f i = 1
      · by_cases pos : 256 ≤ v i
        · have := right pos (by omega) face
          omega
        omega
      have := (away face).1
      omega
    intro face
    have ground (h : air i = false) : v (i+1) ≤ 255 + 228*((i : Int)+1) := by
      by_cases pos : 256 ≤ v i
      · rcases data.2.2.2.2 (.inl h) pos small face with stop | ⟨back,coast⟩
        · omega
        have := (away back).1
        omega
      omega
    refine ⟨?_,by simpa using ground⟩
    apply Int.le_of_not_gt
    intro fast
    have pos : 256 ≤ v i := by omega
    have back : f i ≠ 1 := by
      intro prev
      have := data.1 pos small prev face
      omega
    have := turn pos (by omega) face
    apply none i lo (by omega)
    refine ⟨?_,?_,back,face,by omega,by omega⟩
    · cases h : air (i-1) with
      | true => rfl
      | false => have := (away back).2 h; omega
    cases h : air i with
    | true => rfl
    | false => have := ground h; omega

private def pairRamp (i : Nat) : Int :=
  3259 + 416*min 7 ((i : Int)-11) + 456*max 0 ((i : Int)-18)

private def pairEnvelope (i : Nat) : Int :=
  if i = 0 then 711 else if i < 10 then 711 + 228*((i : Int)+1) else pairRamp (i+1)

private theorem tail (r : Recovery.Trace x b n v f) (len : 21 ≤ n)
    (ten : v 10 ≤ 2991) (back : f 10 ≠ 1 → v 10 ≤ 2763)
    (j : Nat) (lo : 11 ≤ j) (hi : j ≤ n) :
    v j ≤ pairRamp j ∧ (j ≤ 18 → f j ≠ 1 → v j ≤ pairRamp j - 40) := by
  induction lo with
  | refl =>
    have g := (r.step 10 (by omega)).gain
    have h := (r.step 10 (by omega)).right
    have t := (r.step 10 (by omega)).turn
    simp only [Nat.reduceAdd,show pairRamp 11 = 3259 by decide] at *
    by_cases face : f 10 = 1
    · by_cases pos : 256 ≤ v 10
      · have := h pos (by omega) face
        omega
      omega
    have := back face
    omega
  | @step j lo ih =>
    change 11 ≤ j at lo
    obtain ⟨upper,away⟩ := ih (by omega)
    have g := (r.step j (by omega)).gain
    have h := (r.step j (by omega)).right
    have t := (r.step j (by omega)).turn
    rw [Nat.succ_eq_add_one]
    unfold pairRamp at *
    by_cases early : j < 18
    · by_cases face : f j = 1
      · by_cases pos : 256 ≤ v j
        · have := h pos (by omega) face
          omega
        omega
      have := away (by omega) face
      omega
    omega

private theorem isolatedWindow (code : MotionCode rom) (r : Recovery.Trace x b n v f) (len : 21 ≤ n) (endpt : n ≤ 24)
    (calls : Calls rom x b v f air 10) (start : 0 ≤ v 0)
    (none : ∀ i, 1 ≤ i → i ≤ 9 → ¬ AirPair v f air i) :
    ∀ k ≤ n, Window x b k pairEnvelope := by
  have first (i : Nat) (lo : 1 ≤ i) (hi : i ≤ 10) :=
    isolated code r len calls start i (fun j l h ↦ none j l (by omega)) lo hi
  have ten := first 10 (by decide) (by decide)
  have speed (i : Nat) (h : i < n) : v (i+1) ≤ pairEnvelope i := by
    unfold pairEnvelope
    split
    · subst i
      have := r.start
      have := (r.step 0 (by omega)).gain
      omega
    split
    · have := (first (i+1) (by omega) (by omega)).1
      omega
    exact (tail r len (by omega) (fun away ↦ by have := (ten.2 away).1; omega)
      (i+1) (by omega) (by omega)).1
  intro k h i time
  have := speed i (by omega)
  have := r.move i (by omega)
  have ok : ∀ j : Fin 24, 0 ≤ pairEnvelope j.val ∧ pairEnvelope j.val < 10496 :=
    by decide +kernel
  have : 0 ≤ pairEnvelope i ∧ pairEnvelope i < 10496 := ok ⟨i,by omega⟩
  omega

theorem isolatedCost (code : MotionCode rom) (r : Recovery.Trace x b 24 v f)
    (calls : Calls rom x b v f air 10) (start : 0 ≤ v 0)
    (none : ∀ i, 1 ≤ i → i ≤ 9 → ¬ AirPair v f air i) :
    x (b+15) - x b ≤ 2368 ∧ lost x b + 9072 ≤ lost x (b+24) := by
  have win := isolatedWindow code r (by decide) (by decide) calls start none
  have lead := charge (win 15 (by decide))
  have cost := charge (win 24 (by decide))
  rw [show deficit pairEnvelope 15 = 7232 by decide +kernel] at lead
  rw [show deficit pairEnvelope 24 = 9072 by decide +kernel] at cost
  unfold lost at lead
  exact ⟨by omega,cost⟩

theorem isolatedCost21 (code : MotionCode rom) (r : Recovery.Trace x b 21 v f)
    (calls : Calls rom x b v f air 10) (start : 0 ≤ v 0)
    (none : ∀ i, 1 ≤ i → i ≤ 9 → ¬ AirPair v f air i) :
    x (b+15) - x b ≤ 2368 ∧ lost x b + 8720 ≤ lost x (b+21) := by
  have win := isolatedWindow code r (by decide) (by decide) calls start none
  have lead := charge (win 15 (by decide))
  have cost := charge (win 21 (by decide))
  rw [show deficit pairEnvelope 15 = 7232 by decide +kernel] at lead
  rw [show deficit pairEnvelope 21 = 8720 by decide +kernel] at cost
  unfold lost at lead
  exact ⟨by omega,cost⟩

/-- Even without a pipe observation, 23 moves suffice. The
minimum loss after release exceeds the available 8,960 by 16. -/
theorem airPair23 (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (endpt : b+23 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (r : Recovery.Trace x b 23 v f) (calls : Calls rom x b v f air 10)
    (start : 0 ≤ v 0) : ∃ i, 1 ≤ i ∧ i ≤ 9 ∧ AirPair v f air i := by
  apply Classical.byContradiction
  intro bad
  have win := isolatedWindow code r (by decide) (by decide) calls start
    (fun i lo hi p ↦ bad ⟨i,lo,hi,p⟩)
  have lead := charge (win 15 (by decide))
  have cost := charge (win 23 (by decide))
  rw [show deficit pairEnvelope 15 = 7232 by decide] at lead
  rw [show deficit pairEnvelope 23 = 8976 by decide] at cost
  have pre := candidate.2.2.1 s opening
  have post := mono room.cap endpt (by omega)
  have pipe := room.pipe
  have brake := charge room.brake
  rw [show deficit stop 6 = 1936 by decide,show n-6+6=n by omega] at brake
  obtain ⟨hit,pushes,_,_,_,_,rise,_⟩ := candidate.1
  unfold lost at *
  omega

/-- The camera needs eleven drift ticks. Their cost, the impact and
the subsequent recovery exceed the 576-tick room budget. -/
theorem airPairRequired (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (endpt : b+24 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (r : Recovery.Trace x b 24 v f) (calls : Calls rom x b v f air 10)
    (start : 0 ≤ v 0) : ∃ i, 1 ≤ i ∧ i ≤ 9 ∧ AirPair v f air i := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨lead,cost⟩ := isolatedCost code r calls start (fun i lo hi p ↦ bad ⟨i,lo,hi,p⟩)
  have pre := candidate.2.2.1 s opening
  have post := (budget24 code room short endpt).1
  obtain ⟨hit,pushes,_,_,_,_,rise,_⟩ := candidate.1
  unfold lost at *
  omega

/-- The second movement of the first pair advances less than one
pixel. A coin pickup on the first movement cannot carry the next
side probe beyond the tested column by ordinary recovery motion. -/
theorem firstPairStep (code : MotionCode rom) (r : Recovery.Trace x b 21 v f)
    (calls : Calls rom x b v f air 10) (start : 0 ≤ v 0)
    (lo : 1 ≤ i) (hi : i ≤ 9) (pair : AirPair v f air i)
    (first : ∀ j, 1 ≤ j → j < i → ¬ AirPair v f air j) :
    v (i+1) ≤ 711 + 228*((i : Int)+1) ∧ x (b+i+1) - x (b+i) ≤ 176 := by
  have pre (j : Nat) (l : 1 ≤ j) (h : j ≤ i) :=
    isolated code r (by decide) calls start j (fun k low before ↦ first k low (by omega)) l (by omega)
  have last : v (i+1) ≤ 711 + 228*((i : Int)+1) := by
    obtain ⟨_,_,back,away,fast,_⟩ := pair
    have := ((pre i lo (by omega)).2 back).1
    have := (r.step i (by omega)).turn (by omega) (by omega) away
    omega
  have := r.move i (by omega)
  exact ⟨last,by omega⟩

/-- Before the first pair, the same speed envelope still holds.
On its second move use the smaller gain for facing away. -/
theorem pairTravel21 (code : MotionCode rom) (r : Recovery.Trace x b 21 v f)
    (calls : Calls rom x b v f air 10) (start : 0 ≤ v 0)
    (lo : 1 ≤ i) (hi : i ≤ 9) (pair : AirPair v f air i)
    (first : ∀ j, 1 ≤ j → j < i → ¬ AirPair v f air j) :
    ∀ j ≤ i+1, x (b+j) - x b ≤ 1152 ∧ (j ≤ 9 → x (b+j) - x b ≤ 976) := by
  have pre (j : Nat) (l : 1 ≤ j) (h : j ≤ i) :=
    isolated code r (by decide) calls start j (fun k low before ↦ first k low (by omega)) l (by omega)
  have last := (firstPairStep code r calls start lo hi pair first).1
  let u (k : Nat) : Int := 711 + 228*((k : Int)+1)
  intro j endpt
  have win : Window x b j u := by
    intro k hk
    have := r.move k (by omega)
    have cap : v (k+1) ≤ u k := by
      unfold u
      by_cases eq : k = i
      · rwa [eq]
      have := (pre (k+1) (by omega) (by omega)).1
      omega
    have : 0 ≤ u k ∧ u k < 10496 := by unfold u; omega
    omega
  have h := charge win
  have all : ∀ t : Fin 11, 640*(t.val : Int) - deficit u t.val ≤ 1152 := by decide +kernel
  have : 640*(j : Int) - deficit u j ≤ 1152 := all ⟨j,by omega⟩
  have early : ∀ t : Fin 10, 640*(t.val : Int) - deficit u t.val ≤ 976 := by decide
  unfold lost at h
  refine ⟨by omega,fun le ↦ ?_⟩
  have : 640*(j : Int) - deficit u j ≤ 976 := early ⟨j,by omega⟩
  omega

theorem pairTravel (code : MotionCode rom) (r : Recovery.Trace x b 24 v f)
    (calls : Calls rom x b v f air 10) (start : 0 ≤ v 0)
    (lo : 1 ≤ i) (hi : i ≤ 9) (pair : AirPair v f air i)
    (first : ∀ j, 1 ≤ j → j < i → ¬ AirPair v f air j) :
    ∀ j ≤ i+1, x (b+j) - x b ≤ 1152 := by
  have trace : Recovery.Trace x b 21 v f :=
    ⟨r.start,fun j h ↦ r.step j (by omega),fun j h ↦ r.move j (by omega)⟩
  exact fun j h ↦ (pairTravel21 code trace calls start lo hi pair first j h).1

/-- The earlier the first fast pair, the smaller its possible
displacement. If it ends as late as move ten, charge the remaining
eleven moves to the same recovery budget. -/
theorem firstPairInWall (code : MotionCode rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (trace : Recovery.Trace x b 21 v f) (calls : Calls rom x b v f air 10)
    (start : 0 ≤ v 0) (existsPair : ∃ i, 1 ≤ i ∧ i ≤ 9 ∧ AirPair v f air i) :
    ∃ i, 1 ≤ i ∧ i ≤ 9 ∧ AirPair v f air i ∧
      (∀ t, 1 ≤ t → t < i → ¬ AirPair v f air t) ∧
      ∀ j ≤ i+1, 474*256 ≤ x (b+j) ∧ x (b+j) < 488*256 := by
  obtain ⟨i,lo,hi,pair⟩ := existsPair
  have sched := (schedule candidate opening).2.2 left right
  suffices result : ∀ k, 1 ≤ k → k ≤ 9 → AirPair v f air k →
      ∃ j, 1 ≤ j ∧ j ≤ 9 ∧ AirPair v f air j ∧
        ∀ t, 1 ≤ t → t < j → ¬ AirPair v f air t by
    obtain ⟨j,l,h,found,first⟩ := result i lo hi pair
    refine ⟨j,l,h,found,first,?_⟩
    intro t time
    have := pairTravel21 code trace calls start l h found first t time
    have := remaining trace (j := t) (by omega)
    have := candidate.1.2.2.2.2.2.2.1
    by_cases early : t ≤ 9
    · omega
    have tail : Window x (b+10) 11 (fun k ↦ Recovery.limit (10+k)) := by
      intro k hk
      rw [Nat.add_assoc b 10 k]
      exact recovery_window trace (k := 21) (by decide) (by decide) (10+k) (by omega)
    have last := charge tail
    rw [show deficit (fun k ↦ Recovery.limit (10+k)) 11 = 2256 by decide,
        show b+10+11 = b+21 by omega] at last
    have cost := candidate.2.1
    have pre := candidate.2.2.1 s opening
    obtain ⟨hit,pushes,_,_⟩ := candidate.1
    have eq : t = 10 := by omega
    subst t
    unfold lost at last cost pre
    omega
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro l h found
    by_cases earlier : ∃ t, 1 ≤ t ∧ t < k ∧ AirPair v f air t
    · obtain ⟨t,low,lt,p⟩ := earlier
      exact ih t lt low (by omega) p
    exact ⟨k,l,h,found,fun t low lt p ↦ earlier ⟨t,low,lt,p⟩⟩

/-- Both moves of the first pair lie in the tested foot columns.
No drift shortfall or late selector observations are required. -/
theorem pairInWall (code : MotionCode rom) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (r : Recovery.Trace x b 23 v f) (calls : Calls rom x b v f air 10)
    (start : 0 ≤ v 0) :
    ∃ i, 1 ≤ i ∧ i ≤ 9 ∧ AirPair v f air i ∧
      ∀ j ≤ i+1, 474*256 ≤ x (b+j) ∧ x (b+j) < 488*256 := by
  have sched := (schedule candidate opening).2.2 left right
  have endpt := roomForTail room opening (b := b) (by omega) (.inl (by omega))
  have trace : Recovery.Trace x b 21 v f :=
    ⟨r.start,fun i hi ↦ r.step i (by omega),fun i hi ↦ r.move i (by omega)⟩
  have pair := airPair23 code room short (by omega : b+23 ≤ n-6) candidate opening r calls start
  obtain ⟨i,lo,hi,fast,_,bounds⟩ :=
    firstPairInWall code candidate opening left right trace calls start pair
  exact ⟨i,lo,hi,fast,bounds⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.isolatedCost
#print axioms Speedrun.Warps.Skid.airPairRequired
#print axioms Speedrun.Warps.Skid.pairInWall
