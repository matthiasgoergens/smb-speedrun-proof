import Speedrun.FallingBand
import Speedrun.CoastPhase

namespace Speedrun.Warps.Skid
open Selector World11.Bonus

theorem fastExpired (hi : hold ≤ 32) (n : Nat) :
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
theorem launchCrossesWithin (lo : 1 ≤ hold) (hi : hold ≤ 32) (delay : Nat) (offset : Int)
    (i : Nat) (down : 0 ≤ ((launch hold).after (delay+i)).v)
    (inside : 1280 ≤ (256*offset + ((launch hold).after (delay+i)).y) % 4096)
    (width : Nat) (enough : width = 7 ∨ width = 4 ∧ 512 ≤ ((launch hold).after (delay+i)).v) :
    ∃ t, i < t ∧ t ≤ i+width ∧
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
      have h : (s i).hold = 0 ∨ v i + 40*((s i).hold : Int) ≤ 0 := fastExpired hi _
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
  have ceiling (t : Nat) (time : i ≤ t) (limit : t ≤ i+width) :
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
  rcases enough with rfl | ⟨rfl,fast⟩
  · have last := ceiling (i+7) (by omega) (by omega)
    have := bandSpan (y := y) (v := v) (g := 144) i (i+7) (by omega) (by decide)
      down (by omega) (fun t time _ ↦ step t time)
    omega
  change 512 ≤ v i at fast
  have last := ceiling (i+4) (by omega) (by omega)
  have h0 := step i (by omega)
  have h1 := step (i+1) (by omega)
  have h2 := step (i+2) (by omega)
  have h3 := step (i+3) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at h1 h2 h3
  omega

theorem launchCrosses (lo : 1 ≤ hold) (hi : hold ≤ 32) (delay : Nat) (offset : Int)
    (i : Nat) (down : 0 ≤ ((launch hold).after (delay+i)).v)
    (inside : 1280 ≤ (256*offset + ((launch hold).after (delay+i)).y) % 4096) :
    ∃ t, i < t ∧ t ≤ i+7 ∧
      (256*offset + ((launch hold).after (delay+t)).y) % 4096 < 1280 :=
  launchCrossesWithin lo hi delay offset i down inside 7 (.inl rfl)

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
    ∃ i t j, a+1 ≤ i ∧ i < t ∧ t < j ∧ j < b ∧ x i ≤ x (a+1) ∧ t ≤ i+7 ∧
      x i < x (i+1) ∧ x j < x (j+1) ∧
      x (t+1) ≤ x t ∧
      (256*offset + ((launch hold).after (delay+(t-(a+1)))).y)%4096 < 1280 := by
  obtain ⟨_,_,duration,_,travel,_⟩ := candidate.1
  obtain ⟨i,j,start,gap,finish,pos,one,two⟩ :=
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
  refine ⟨i,t,j,start,limits.1,by omega,finish,pos,by unfold t; omega,one,two,stuck,?_⟩
  rwa [show t-(a+1) = k by unfold t; omega]

/-- By move eight a descending fast jump travels at least 1008
subpixels per tick. The last four probes cannot all avoid landing
offsets, even when the launch pixel is not a multiple of sixteen. -/
theorem lateWindow (lo : 1 ≤ hold) (hi : hold ≤ 32) (delay : Nat) (offset : Int)
    (down : 0 ≤ ((launch hold).after delay).v) :
    ∃ t, 7 ≤ t ∧ t ≤ 10 ∧ (256*offset + ((launch hold).after (delay+t)).y)%4096 < 1280 := by
  let s (t : Nat) := (launch hold).after (delay+t)
  let y (t : Nat) := 256*offset + (s t).y
  have next (t : Nat) : s (t+1) = (s t).step := by
    unfold s
    rw [← Nat.add_assoc,Flight.after_add]
    rfl
  have speed (t : Nat) : min 1024 (144*(t : Int)) ≤ (s t).v ∧ (s t).hold = 0 := by
    induction t with
    | zero =>
      have h := fastExpired hi delay
      dsimp only at h
      simp only [s,Nat.add_zero]
      omega
    | succ t ih =>
      rw [next]
      simp only [Flight.step,ih.2,↓reduceIte]
      exact ⟨by split <;> omega,trivial⟩
  have motion (t : Nat) (late : 7 ≤ t) :
      y t + 1008 ≤ y (t+1) ∧ y (t+1) / 256 ≤ y t / 256 + 5 := by
    have move : y (t+1) = y t + (s t).v := by
      unfold y
      rw [next]
      simp [Flight.step,Int.add_assoc]
    have fast := (speed t).1
    have h : HeightSpeed (s t).v ((s t).y%256).toNat := fastFlightCap lo hi _
    have frac : y t % 256 = (s t).y % 256 := by unfold y; omega
    unfold HeightSpeed at h
    omega
  apply Classical.byContradiction
  intro none
  have band (t : Nat) (l : 7 ≤ t) (h : t ≤ 10) : 1280 ≤ y t % 4096 :=
    Int.le_of_not_gt (fun bad ↦ none ⟨t,l,h,bad⟩)
  have room (t : Nat) (l : 7 ≤ t) (h : t ≤ 10) : y t < 4096*(y 7 / 4096 + 1) := by
    induction l with
    | refl => omega
    | @step t lt ih =>
      have := ih (by omega)
      change 7 ≤ t at lt
      have := motion t lt
      have := band (t+1) (by omega) h
      rw [Nat.succ_eq_add_one]
      omega
  have := room 10 (by decide) (by decide)
  have := band 7 (by decide) (by decide)
  have a : y 7 + 1008 ≤ y 8 := (motion 7 (by decide)).1
  have b : y 8 + 1008 ≤ y 9 := (motion 8 (by decide)).1
  have c : y 9 + 1008 ≤ y 10 := (motion 9 (by decide)).1
  omega

theorem pauseBounds (code : MotionCode rom) (wall : ImpedeBlock rom)
    (index : Index.Code rom bg hs pcs) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (endpt : b+26 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (seq : Sequence rom x b v f air) (hit : FirstWall rom x b v f air)
    (calls : ∀ i, a+1 ≤ i → i < b → DriftCall rom (x i) (x (i+1)))
    (start : a+1 ≤ t) (time : t < b) (stuck : x (t+1) ≤ x t) :
    b = a+12 ∧ 256 ≤ slip x a b ∧ slip x a b ≤ 367 ∧
    (∀ i, a+1 ≤ i → i < b → i ≠ t → 145 ≤ x (i+1) - x i) ∧
    (∀ j, t < j → j ≤ b → 256*((j : Int)-a-2)-111 ≤ x j - x (a+1) ∧
      x j - x (a+1) ≤ 256*((j : Int)-a-2)) := by
  have rows := (firstWall code wall room short endpt candidate opening seq hit).2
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
  refine ⟨bounds.1,bounds.2.1,bounds.2.2,?_,?_⟩
  · intro i l h ne
    by_cases before : i < t
    · have := mono (a+1) i (by omega) l (by omega)
      have := mono (i+1) t (by omega) before (by omega)
      unfold slip at *
      omega
    have := mono (t+1) i (by omega) (by omega) (by omega)
    have := mono (i+1) b (by omega) h (by omega)
    unfold slip at *
    omega
  intro j l h
  have := mono (t+1) j (by omega) l h
  have := mono j b (by omega) h (by omega)
  unfold slip at *
  omega

/-- Even allowing a fast flight to cross rows, a first-move
correction forces exactly one interruption, on drift tick eight.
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
      ∃ t, t = a+8 ∧ -111 ≤ x (t+1) - x t ∧ x (t+1) ≤ x t ∧
        (256*offset + ((launch hold).after (delay+(t-(a+1)))).y)%4096 < 1280 ∧
        (466*256 ≤ x (a+1) → x (a+1) < 469*256 → 468*256 ≤ x t ∧ x t < 476*256) ∧
        ∀ i, a+1 ≤ i → i < b → i ≠ t → 145 ≤ x (i+1) - x i := by
  obtain ⟨p,t,q,hp,pt,tq,hq,_,_,_,_,stuck,window⟩ :=
    landingBetween code index candidate calls lo hi delay offset push
  obtain ⟨clock,low,high,others,rest⟩ :=
    pauseBounds code wall index room short endpt candidate opening seq hit calls
      (by omega : a+1 ≤ t) (by omega) stuck
  have bounds := And.intro clock (And.intro low high)
  have first := rest (t+1) (by omega) (by omega)
  have before : x t - x (a+1) ≤ 256*((t : Int)-a-1) := by
    suffices h : ∀ i, a+1 ≤ i → i ≤ t → x i - x (a+1) ≤ 256*((i : Int)-a-1) from
      h t (by omega) (by omega)
    intro i l h
    induction l with
    | refl => omega
    | @step i l ih =>
      have := ih (by omega)
      have := (calls i l (by omega)).cap code index
      rw [Nat.succ_eq_add_one]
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
  have down := (push (a+1) (by omega) (by omega)
    (by have := others (a+1) (by omega) (by omega) (by omega); omega)).1
  rw [Nat.sub_self,Nat.add_zero] at down
  obtain ⟨k,kl,kh,cross⟩ := lateWindow lo hi delay offset down
  have exactTick : t = a+8 := by
    by_cases eq : a+1+k = t
    · omega
    have := others (a+1+k) (by omega) (by omega) eq
    have missed := (push (a+1+k) (by omega) (by omega) (by omega)).2
    rw [show a+1+k-(a+1) = k by omega] at missed
    omega
  refine ⟨bounds.1,bounds.2.1,bounds.2.2,t,exactTick,?_,stuck,window,?_,others⟩
  all_goals unfold slip at *
  · omega
  intros
  omega

/-- Timing alone admits a gap at the eighth probe. A free flight
from Y = 176 reaches that probe with packed downward speed 1032.
This is a vertical example only, without horizontal reachability. -/
theorem eighthProbe :
    (List.range 11).map (fun i ↦ 176 + ((launch 11).after (17+i)).y / 256) =
      [118,118,119,120,122,124,127,130,134,138,142] ∧
    ((launch 11).after 24).v = 1032 := by decide +kernel

/-- A free jump from Y = 163 can spend four successive probes
in the second band after crossing the first landing window.
No claim about the availability of this launch in the room. -/
theorem fourAfterCrossing :
    (List.range 9).map (fun i ↦ 163 + ((launch 3).after (12+i)).y / 256) =
      [127,128,129,131,133,136,139,143,147] ∧
    ((launch 3).after 16).v = 712 := by decide +kernel

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.launchCrosses
#print axioms Speedrun.Warps.Skid.landingBetween
#print axioms Speedrun.Warps.Skid.flightFirstWall
#print axioms Speedrun.Warps.Skid.eighthProbe
#print axioms Speedrun.Warps.Skid.fourAfterCrossing
