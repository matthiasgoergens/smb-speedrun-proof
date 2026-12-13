import Speedrun.FallingBand
import Speedrun.CoastPhase

namespace Speedrun.Warps.Skid
open Selector World11.Bonus

private theorem expired (hi : hold ≤ 32) (n : Nat) :
    let s := (launch hold).after n
    s.hold = 0 ∨ s.v + 40*(s.hold : Int) ≤ 0 := by
  induction n with
  | zero => simp [launch,Flight.after]; omega
  | succ n ih =>
    rw [Flight.after_add]
    simp only [Flight.after,Flight.step]
    dsimp only at ih
    split <;> repeat' split <;> omega

/-- A fast jump, shifted by an arbitrary pixel offset. If the
descending foot probes start at offsets 5..15, the next seven
updates include an offset 0..4. This uses the fractional speed cap,
including the two phases above five pixels per tick. -/
theorem launchCrosses (lo : 1 ≤ hold) (hi : hold ≤ 32) (delay : Nat) (offset : Int)
    (i : Nat) (down : 0 ≤ ((launch hold).after (delay+i)).v)
    (inside : 1280 ≤ (256*offset + ((launch hold).after (delay+i)).y) % 4096) :
    ∃ t, i < t ∧ t ≤ i+7 ∧
      (256*offset + ((launch hold).after (delay+t)).y) % 4096 < 1280 := by
  let s (t : Nat) := (launch hold).after (delay+t)
  let y (t : Nat) := 256*offset + (s t).y
  let v (t : Nat) := (s t).v
  change 0 ≤ v i at down
  change 1280 ≤ y i % 4096 at inside
  have next (t : Nat) : s (t+1) = (s t).step := by
    unfold s
    rw [← Nat.add_assoc,Flight.after_add]
    rfl
  have fall (t : Nat) (time : i ≤ t) : 0 ≤ v t ∧ (s t).hold = 0 := by
    induction time with
    | refl =>
      have h : (s i).hold = 0 ∨ v i + 40*((s i).hold : Int) ≤ 0 := expired hi _
      exact ⟨down,by omega⟩
    | @step t _ ih =>
      obtain ⟨pos,zero⟩ := ih
      unfold v at *
      rw [Nat.succ_eq_add_one,next]
      simp only [Flight.step,zero,↓reduceIte]
      exact ⟨by split <;> omega,trivial⟩
  have step (t : Nat) (time : i ≤ t) :
      y t + v t ≤ y (t+1) ∧ min 1024 (v t + 144) ≤ v (t+1) := by
    unfold y v
    rw [next]
    simp only [Flight.step,(fall t time).2,↓reduceIte]
    split <;> omega
  apply Classical.byContradiction
  intro none
  have ceiling (t : Nat) (time : i ≤ t) (limit : t ≤ i+7) :
      y t < 4096*(y i / 4096 + 1) := by
    induction time with
    | refl => omega
    | @step t time ih =>
      change i ≤ t at time
      have prev := ih (by omega)
      have band : 1280 ≤ y (t+1) % 4096 :=
        Int.le_of_not_gt fun bad ↦ none ⟨t+1,by omega,limit,bad⟩
      have cap : v t + (s t).y % 256 < 1536 := by
        have h : HeightSpeed (v t) ((s t).y%256).toNat := fastFlightCap lo hi _
        unfold HeightSpeed at h
        omega
      have move : y (t+1) = y t + v t := by
        unfold y v
        rw [next]
        simp [Flight.step,Int.add_assoc]
      have frac : y t % 256 = (s t).y % 256 := by unfold y; omega
      rw [Nat.succ_eq_add_one]
      omega
  have last := ceiling (i+7) (by omega) (by omega)
  have := bandSpan (y := y) (v := v) (g := 144) i (i+7) (by omega) (by decide)
    down (by omega) (fun t time _ ↦ step t time)
  omega

/-- A qualifying drift driven only by descending foot pushes in a
single fast flight must cross a landing window strictly between
two gains. The crossing alone does not establish tile occupancy. -/
theorem landingBetween (code : MotionCode rom) (index : Index.Code rom bg hs pcs)
    (candidate : FourTwo.Contender x a b)
    (calls : ∀ i, a+1 ≤ i → i < b → DriftCall rom (x i) (x (i+1)))
    (lo : 1 ≤ hold) (hi : hold ≤ 32) (delay : Nat) (offset : Int)
    (push : ∀ i, a+1 ≤ i → i < b → x i < x (i+1) →
      let s := (launch hold).after (delay + (i-(a+1)))
      0 ≤ s.v ∧ 1280 ≤ (256*offset+s.y)%4096) :
    ∃ i t j, a+1 ≤ i ∧ i < t ∧ t < j ∧ j < b ∧ x i < x (i+1) ∧ x j < x (j+1) ∧
      x (t+1) ≤ x t ∧
      (256*offset + ((launch hold).after (delay+(t-(a+1)))).y)%4096 < 1280 := by
  obtain ⟨_,_,duration,_,travel,_⟩ := candidate.1
  obtain ⟨i,j,start,gap,finish,one,two⟩ :=
    separated (a := a) (b := b) (x := x) (k := 7)
      (fun k l h ↦ (calls k l h).cap code index) (by omega) (by omega)
  obtain ⟨down,inside⟩ := push i start (by omega) one
  obtain ⟨k,afterI,beforeJ,landing⟩ :=
    launchCrosses lo hi delay offset (i-(a+1)) down inside
  let t := a+1+k
  have limits : i < t ∧ t ≤ j := by unfold t; omega
  have stuck : x (t+1) ≤ x t := by
    apply Int.le_of_not_gt
    intro gain
    have missed := (push t (by omega) (by omega) gain).2
    rw [show t-(a+1) = k by unfold t; omega] at missed
    omega
  have ne : t ≠ j := by intro eq; rw [eq] at stuck; omega
  refine ⟨i,t,j,start,limits.1,by omega,finish,one,two,stuck,?_⟩
  rwa [show t-(a+1) = k by unfold t; omega]

/-- Even allowing a fast flight to cross rows, a first-move
correction forces exactly one interruption, on drift tick 4..8.
The other ten ticks must each advance at least 145 subpixels. -/
theorem flightFirstWall (code : MotionCode rom) (wall : ImpedeBlock rom)
    (index : Index.Code rom bg hs pcs) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (endpt : b+26 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (seq : Sequence rom x b v f air) (hit : FirstWall rom x b v f air)
    (calls : ∀ i, a+1 ≤ i → i < b → DriftCall rom (x i) (x (i+1)))
    (lo : 1 ≤ hold) (hi : hold ≤ 32) (delay : Nat) (offset : Int)
    (push : ∀ i, a+1 ≤ i → i < b → x i < x (i+1) →
      let s := (launch hold).after (delay + (i-(a+1)))
      0 ≤ s.v ∧ 1280 ≤ (256*offset+s.y)%4096) :
    b = a+12 ∧ 256 ≤ slip x a b ∧ slip x a b ≤ 367 ∧
      ∃ t, a+4 ≤ t ∧ t ≤ a+8 ∧ -111 ≤ x (t+1) - x t ∧ x (t+1) ≤ x t ∧
        (256*offset + ((launch hold).after (delay+(t-(a+1)))).y)%4096 < 1280 ∧
        (466*256 ≤ x (a+1) → x (a+1) < 469*256 → 468*256 ≤ x t ∧ x t < 476*256) ∧
        ∀ i, a+1 ≤ i → i < b → i ≠ t → 145 ≤ x (i+1) - x i := by
  have rows := (firstWall code wall room short endpt candidate opening seq hit).2
  obtain ⟨p,t,q,hp,pt,tq,hq,_,_,stuck,window⟩ :=
    landingBetween code index candidate calls lo hi delay offset push
  have mono (i j : Nat) (l : a+1 ≤ i) (order : i ≤ j) (h : j ≤ b) :
      slip x a i ≤ slip x a j := by
    induction order with
    | refl => exact Int.le_refl _
    | @step j lower ih =>
      change i ≤ j at lower
      have := ih (by omega)
      have := (calls j (by omega) h).cap code index
      rw [Nat.succ_eq_add_one]
      unfold slip at *
      omega
  have pre := mono (a+1) t (by omega) (by omega) (by omega)
  have post := mono (t+1) b (by omega) (by omega) (by omega)
  have bounds : b = a+12 ∧ 256 ≤ slip x a b ∧ slip x a b ≤ 367 := by
    unfold slip at *
    omega
  have others (i : Nat) (l : a+1 ≤ i) (h : i < b) (ne : i ≠ t) :
      145 ≤ x (i+1) - x i := by
    by_cases before : i < t
    · have := mono (a+1) i (by omega) l (by omega)
      have := mono (i+1) t (by omega) before (by omega)
      unfold slip at *
      omega
    have := mono (t+1) i (by omega) (by omega) (by omega)
    have := mono (i+1) b (by omega) h (by omega)
    unfold slip at *
    omega
  have interruption (i : Nat) (start : a+1 ≤ i) (finish : i+7 < b) : i ≤ t ∧ t ≤ i+7 := by
    apply Classical.byContradiction
    intro outside
    obtain ⟨down,inside⟩ := push i start (by omega) (by have := others i start (by omega) (by omega); omega)
    obtain ⟨k,afterI,beforeJ,landing⟩ :=
      launchCrosses lo hi delay offset (i-(a+1)) down inside
    have adv := others (a+1+k) (by omega) (by omega) (by omega)
    have missed := (push (a+1+k) (by omega) (by omega) (by omega)).2
    rw [show a+1+k-(a+1) = k by omega] at missed
    omega
  have := interruption (a+1) (by omega) (by omega)
  have := interruption (a+4) (by omega) (by omega)
  refine ⟨bounds.1,bounds.2.1,bounds.2.2,t,by omega,by omega,?_,stuck,window,?_,others⟩
  all_goals unfold slip at *
  · omega
  intros
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.launchCrosses
#print axioms Speedrun.Warps.Skid.landingBetween
#print axioms Speedrun.Warps.Skid.flightFirstWall
