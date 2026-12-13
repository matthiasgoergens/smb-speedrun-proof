import Speedrun.SecondReset
import Speedrun.DriftCap

namespace Speedrun.Warps.Skid
open Selector

/-- One falling pass through one row. Y and the speed for the
next update are packed in 256ths of a pixel. Only ticks gaining X
must be in the eleven-pixel foot band. Between two such ticks,
allow the ordinary terminal speed clamp and faster falls. -/
structure FallingBand (x y v : Nat → Int) (a b : Nat) (row g : Int) : Prop where
  band : ∀ i, a+1 ≤ i → i < b → x i < x (i+1) →
    4096*row + 1280 ≤ y i ∧ y i < 4096*row + 4096 ∧ 0 ≤ v i
  fall : ∀ i j, a+1 ≤ i → i < j → j < b → x i < x (i+1) → x j < x (j+1) →
    ∀ t, i ≤ t → t < j →
      y t + v t ≤ y (t+1) ∧ min 1024 (v t + g) ≤ v (t+1)

/-- A total gain above k pixels needs two advancing updates at
least k ticks apart. Neutral and backward moves are unrestricted. -/
theorem separated {x : Nat → Int} {a b k : Nat} (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ (256 : Int))
    (gain : 256*(k : Int) < x b - x (a+1)) (time : a+1 ≤ b) :
    ∃ i j, a+1 ≤ i ∧ i+k ≤ j ∧ j < b ∧ x i ≤ x (a+1) ∧ x i < x (i+1) ∧ x j < x (j+1) := by
  have start : ∃ i, a+1 ≤ i ∧ i < b ∧ x i ≤ x (a+1) ∧ x i < x (i+1) := by
    apply Classical.byContradiction
    intro none
    have down (t : Nat) (lo : a+1 ≤ t) (hi : t ≤ b) : x t ≤ x (a+1) := by
      induction lo with
      | refl => exact Int.le_refl _
      | @step i lo ih =>
        have h := ih (by omega)
        exact Int.le_trans (Int.le_of_not_gt (fun adv ↦ none ⟨i,lo,hi,h,adv⟩)) h
    have := down b time (by omega)
    omega
  obtain ⟨i,lo,hi,pos,adv⟩ := start
  apply Classical.byContradiction
  intro none
  have reach (t : Nat) (l : i ≤ t) (h : t ≤ b) :
      x t - x i ≤ 256*((min (t-i) k : Nat) : Int) := by
    induction l with
    | refl => simp
    | @step t lt ih =>
      change i ≤ t at lt
      rw [Nat.succ_eq_add_one]
      have := ih (by omega)
      by_cases after : i+k ≤ t
      · have : x (t+1) ≤ x t :=
          Int.le_of_not_gt (fun rise ↦ none ⟨i,t,lo,after,h,pos,adv,rise⟩)
        omega
      have := cap t (by omega) h
      omega
  have := reach b (by omega) (by omega)
  omega

theorem bandDistance {y v : Nat → Int} {g : Int} (i j : Nat) (gap : i+7 ≤ j)
    (rate : 96 ≤ g) (initial : 0 ≤ v i) (distance : y j - y i < 2816)
    (step : ∀ t, i ≤ t → t < j →
      y t + v t ≤ y (t+1) ∧ min 1024 (v t + g) ≤ v (t+1)) :
    2016 + 7*v i ≤ y j - y i ∧ j ≤ i+8 ∧ g < 135 ∧ v i ≤ 114 ∧ (i+8 ≤ j → g ≤ 100 ∧ v i ≤ 15 ∧ 2688 + 8*v i ≤ y j - y i) := by
  have mono (t : Nat) (lo : i ≤ t) (hi : t ≤ j) : 0 ≤ v t ∧ y t ≤ y j := by
    have forward (r : Nat) (l : i ≤ r) (h : r ≤ j) : 0 ≤ v r ∧ (t ≤ r → y t ≤ y r) := by
      induction l with
      | refl =>
        refine ⟨initial,fun le ↦ ?_⟩
        rw [show t = i by omega]
        exact Int.le_refl _
      | @step r l ih =>
        have := ih (by omega)
        have hstep : y r + v r ≤ y r.succ ∧ min 1024 (v r + g) ≤ v r.succ := step r l h
        by_cases last : t = r+1
        · rw [last]
          exact ⟨by omega,fun _ ↦ Int.le_refl _⟩
        exact ⟨by omega,by omega⟩
    exact ⟨(forward t lo hi).1,(forward j (by omega) (by omega)).2 hi⟩
  have s0 := step i (by omega) (by omega)
  have s1 := step (i+1) (by omega) (by omega)
  have s2 := step (i+2) (by omega) (by omega)
  have s3 := step (i+3) (by omega) (by omega)
  have s4 := step (i+4) (by omega) (by omega)
  have s5 := step (i+5) (by omega) (by omega)
  have s6 := step (i+6) (by omega) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at s1 s2 s3 s4 s5 s6
  have end7 := (mono (i+7) (by omega) gap).2
  have edge (longer : i+8 ≤ j) : j = i+8 ∧ g ≤ 100 ∧ v i ≤ 15 ∧ 2688 + 8*v i ≤ y j - y i := by
    have s7 := step (i+7) (by omega) longer
    simp only [Nat.add_assoc,Nat.reduceAdd] at s7
    have end8 := (mono (i+8) (by omega) longer).2
    by_cases nine : i+9 ≤ j
    · have s8 := step (i+8) (by omega) nine
      simp only [Nat.add_assoc,Nat.reduceAdd] at s8
      have end9 := (mono (i+9) (by omega) nine).2
      omega
    exact ⟨by omega,by omega,by omega,by omega⟩
  have slow : v i ≤ 114 := by omega
  exact ⟨by omega,by omega,by omega,slow,by intro longer; exact (edge longer).2⟩

theorem bandSpan {y v : Nat → Int} {g : Int} (i j : Nat) (gap : i+7 ≤ j)
    (rate : 96 ≤ g) (initial : 0 ≤ v i) (distance : y j - y i < 2816)
    (step : ∀ t, i ≤ t → t < j →
      y t + v t ≤ y (t+1) ∧ min 1024 (v t + g) ≤ v (t+1)) :
    j ≤ i+8 ∧ g < 135 ∧ v i ≤ 114 ∧ (i+8 ≤ j → g ≤ 100 ∧ v i ≤ 15 ∧ 2688 + 8*v i ≤ y j - y i) :=
  (bandDistance i j gap rate initial distance step).2

private theorem spread (band : FallingBand x y v a b row g)
    (i j : Nat) (start : a+1 ≤ i) (gap : i+7 ≤ j) (finish : j < b)
    (one : x i < x (i+1)) (two : x j < x (j+1)) (rate : 96 ≤ g) :
    j ≤ i+8 ∧ g < 135 ∧ v i ≤ 114 ∧ (i+8 ≤ j → g ≤ 100 ∧ v i ≤ 15 ∧ 2688 + 8*v i ≤ y j - y i) := by
  have step := band.fall i j start (by omega) finish one two
  obtain ⟨low,_,initial⟩ := band.band i start (by omega) one
  have high := (band.band j (by omega) finish two).2.1
  exact bandSpan i j gap rate initial (by omega) step

/-- Even the slowest of the three dry-land falling adders leaves
room for at most nine advancing ticks. At 112 the limit is eight,
and at 144 it is seven. The initial speed matters at the boundary. -/
theorem FallingBand.gain (band : FallingBand x y v a b row g)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (time : a+1 ≤ b) (rate : 96 ≤ g) :
    x b - x (a+1) ≤ 2304 ∧
    (2048 < x b - x (a+1) → g ≤ 100 ∧ ∃ i, a+1 ≤ i ∧ i+8 < b ∧
      x i < x (i+1) ∧ 0 ≤ v i ∧ v i ≤ 15) ∧
    (1792 < x b - x (a+1) → g < 135 ∧ ∃ i, a+1 ≤ i ∧ i+7 < b ∧
      x i < x (i+1) ∧ 0 ≤ v i ∧ v i ≤ 114) := by
  refine ⟨?_,?_,?_⟩
  · apply Int.le_of_not_gt
    intro high
    obtain ⟨i,j,lo,gap,hi,_,one,two⟩ := separated (k := 9) cap high time
    have := (spread band i j lo (by omega) hi one two rate).1
    omega
  · intro high
    obtain ⟨i,j,lo,gap,hi,_,one,two⟩ := separated (k := 8) cap high time
    obtain ⟨limit,speed,_⟩ := (spread band i j lo (by omega) hi one two rate).2.2.2 gap
    exact ⟨limit,i,lo,by omega,one,(band.band i lo (by omega) one).2.2,speed⟩
  intro high
  obtain ⟨i,j,lo,gap,hi,_,one,two⟩ := separated (k := 7) cap high time
  obtain ⟨_,limit,speed,_⟩ := spread band i j lo gap hi one two rate
  exact ⟨limit,i,lo,by omega,one,(band.band i lo (by omega) one).2.2,speed⟩

/-- Consequences for a contender, using ROM-backed horizontal calls
and a projected fall. The adder and vertical continuity are hypotheses. -/
theorem fallingContender (code : MotionCode rom) (index : Index.Code rom bg hs pcs)
    (candidate : FourTwo.Contender x a b) (band : FallingBand x y v a b row g)
    (rate : 96 ≤ g) (calls : ∀ i, a+1 ≤ i → i < b → DriftCall rom (x i) (x (i+1))) :
    g < 135 ∧ x b - x (a+1) ≤ 2304 ∧
      (101 ≤ g → x b - x (a+1) ≤ 2048) ∧
      ∃ i, a+1 ≤ i ∧ i+7 < b ∧ x i < x (i+1) ∧ 0 ≤ v i ∧ v i ≤ 114 := by
  obtain ⟨_,_,duration,_,travel,_⟩ := candidate.1
  obtain ⟨nine,eight,seven⟩ :=
    band.gain (fun i lo hi ↦ (calls i lo hi).cap code index) (by omega) rate
  obtain ⟨limit,speed⟩ := seven (by omega)
  exact ⟨limit,nine,fun h ↦ Int.le_of_not_gt (fun gain ↦ by have := (eight gain).1; omega),speed⟩

theorem noFallingFirstWall (code : MotionCode rom) (wall : ImpedeBlock rom)
    (index : Index.Code rom bg hs pcs) (room : FreezeSearch.Room x n count)
    (short : n ≤ 576) (endpt : b+26 ≤ n-6)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (seq : Sequence rom x b v f air) (band : FallingBand x y w a b row g)
    (rate : 96 ≤ g) (calls : ∀ i, a+1 ≤ i → i < b → DriftCall rom (x i) (x (i+1))) :
    ¬ FirstWall rom x b v f air := by
  intro hit
  have nine := (fallingContender code index candidate band rate calls).2.1
  have rows := (firstWall code wall room short endpt candidate opening seq hit).2
  unfold slip at rows
  omega

/-- Height and speed after h updates at the medium jump's initial
gravity and m at the falling rate, starting on a 16-pixel boundary.
Use this only at non-negative speeds below 16, before any speed cap. -/
def MediumPhase (y v : Int) :=
  ∃ h m : Nat, v = -1024 + 30*(h : Int) + 96*m ∧
    y%4096 = (-1024*((h : Int)+m) + 15*h*((h : Int)-1) +
      30*h*m + 48*m*((m : Int)-1))%4096

theorem MediumPhase.miss (phase : MediumPhase y v) (lo : 0 ≤ v) (hi : v ≤ 15) :
    y%4096 < 1280 ∨ 1408 ≤ y%4096 := by
  obtain ⟨h,m,speed,height⟩ := phase
  have checked : ∀ i : Fin 35, ∀ j : Fin 11,
      let a : Int := i.val
      let b : Int := j.val
      let w := -1024 + 30*a + 96*b
      let z := (-1024*(a+b) + 15*a*(a-1) + 30*a*b + 48*b*(b-1))%4096
      0 ≤ w → w ≤ 15 → z < 1280 ∨ 1408 ≤ z := by decide +kernel
  rw [height]
  exact checked ⟨h,by omega⟩ ⟨m,by omega⟩ (by dsimp; omega) (by dsimp; omega)

/-- A ninth advance needs the first probe within the lowest half
pixel of the band. No ordinary aligned medium launch has that phase. -/
theorem FallingBand.eightOfMiss (band : FallingBand x y v a b row g)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (time : a+1 ≤ b) (rate : 96 ≤ g)
    (phase : g ≤ 100 → ∀ i, a+1 ≤ i → i+8 < b → x i < x (i+1) →
      0 ≤ v i → v i ≤ 15 →
      y i < 4096*row + 1280 ∨ 4096*row + 1408 ≤ y i + 8*v i) :
    x b - x (a+1) ≤ 2048 := by
  apply Int.le_of_not_gt
  intro gain
  obtain ⟨i,j,lo,gap,hi,_,one,two⟩ := separated (k := 8) cap gain time
  obtain ⟨limit,slow,distance⟩ := (spread band i j lo (by omega) hi one two rate).2.2.2 gap
  obtain ⟨bottom,_,initial⟩ := band.band i lo (by omega) one
  have top := (band.band j (by omega) hi two).2.1
  have := phase limit i lo (by omega) one initial slow
  omega

theorem FallingBand.eight (band : FallingBand x y v a b row g)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (time : a+1 ≤ b) (rate : 96 ≤ g)
    (phase : g ≤ 100 → ∀ i, a+1 ≤ i → i+8 < b → x i < x (i+1) →
      0 ≤ v i → v i ≤ 15 → MediumPhase (y i) (v i)) :
    x b - x (a+1) ≤ 2048 := by
  apply band.eightOfMiss cap time rate
  intro limit i lo hi gain down slow
  have := (phase limit i lo hi gain down slow).miss down slow
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.fallingContender
#print axioms Speedrun.Warps.Skid.noFallingFirstWall
#print axioms Speedrun.Warps.Skid.FallingBand.eight
