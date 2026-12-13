import Speedrun.ContactClock

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- Only pairs of large resets at least eight moves apart need a
vertical trace. The intervening probes need no collision labels. -/
structure RetreatBand (x v y u : Nat → Int) (l b : Nat) (row : Int) : Prop where
  span : ∀ p q, l ≤ p → p+8 ≤ q → q < b → LargeReset x v p → LargeReset x v q →
    4096*row+1280 ≤ y p ∧ y q < 4096*row+4096 ∧ 0 ≤ u p ∧
    ∀ t, p ≤ t → t < q →
      y t + u t ≤ y (t+1) ∧ min 1024 (u t + 96) ≤ u (t+1)

theorem RetreatBand.tight (band : RetreatBand x v y u l b row)
    (lo : l ≤ p) (gap : p+8 ≤ q) (hi : q < b)
    (first : LargeReset x v p) (last : LargeReset x v q) :
    q = p+8 ∧ 0 ≤ u p ∧ u p ≤ 15 ∧
      4096*row+1280 ≤ y p ∧ y p + 8*u p < 4096*row+1408 := by
  obtain ⟨low,high,down,step⟩ := band.span p q lo gap hi first last
  obtain ⟨bound,_,_,edge⟩ := bandSpan p q (by omega) (Int.le_refl 96) down (by omega) step
  obtain ⟨_,_,_⟩ := edge gap
  omega

/-- A retreat in the side columns cannot be the first drift move.
Its outgoing speed bounds all remaining travel, so it cannot be one
of the last two moves either. -/
theorem BackMove.interior (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (time : b-(a+1) ≤ 15) (budget : slip x a b ≤ 927)
    (clock : 384*((b:Int)-a-1) + slip x a b ≤ 6048)
    (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (lo : a+1 ≤ d) (hi : d < b) (left : 469*256 ≤ x d) (wall : x d < 476*256)
    (back : BackMove x v d) : a+2 ≤ d ∧ d+3 ≤ b ∧ a+11 ≤ b := by
  have drop := (back.net steps start time budget clock lo hi).1
  have pre := steps.average start (by omega : a+1+(d-(a+1)) ≤ b) (by omega)
  rw [show a+1+(d-(a+1)) = d by omega] at pre
  have tail : BurstSteps x v f (d+1) b := fun t l h ↦ steps t (by omega) h
  have post := tail.average back.1 (by omega : d+1+(b-(d+1)) ≤ b) (by omega)
  rw [show d+1+(b-(d+1)) = b by omega] at post
  omega

/-- A retreat with no other missed reset would put two resets at
least nine moves apart. With one miss, only the first two drift
moves can be exceptional, in a specific order. -/
theorem MissWindow.sideBand (win : MissWindow x v a b n d i)
    (band : RetreatBand x v y u (a+1) b row)
    (interior : a+2 ≤ d ∧ d+3 ≤ b ∧ a+11 ≤ b)
    (left : 469*256 ≤ x d) (miss : Miss x v (a+1) b d i) :
    i = 201 ∧ d = 202 ∧ 120000 ≤ x 201 ∧ x 201 < 120064 ∧
    120064 ≤ x 202 ∧ x 202 < 120128 ∧ x 203 < 119904 ∧
    0 ≤ u 203 ∧ u 203 ≤ 15 ∧
    4096*row+1280 ≤ y 203 ∧ y 203 + 8*u 203 < 4096*row+1408 := by
  obtain ⟨ha,hb,_,_,pos,_,_,pair,other,_⟩ := win
  have edge (p q : Nat) (l : a+1 ≤ p) (gap : p+8 ≤ q) (h : q < b)
      (pd : p ≠ d) (pi : p ≠ i) (qd : q ≠ d) (qi : q ≠ i) :=
    band.tight l gap h (other p l (by omega) pd pi).1 (other q (by omega) h qd qi).1
  obtain ⟨lo,hi,ne,_⟩ := miss
  have im : i = 201 := by
    apply Classical.byContradiction
    intro no
    by_cases last : i = 211
    · have := edge 201 210 (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega)
      omega
    have := edge 201 211 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    omega
  subst i
  have dm : d = 202 := by
    apply Classical.byContradiction
    intro no
    have := edge 202 211 (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega)
    omega
  subst d
  have := edge 203 211 (by omega) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega)
  simp only [ha,Nat.reduceAdd] at pos pair
  omega

/-- The remaining phase can be checked at just one move. A medium
jump may start with any fractional height above a tile boundary. -/
def SideBand (rom : ROM) (x v : Nat → Int) (a b n : Nat) :=
  PipeScroll.FullTail rom x a b n ∧
  ∃ d y u row, a+1 ≤ d ∧ d < b ∧ SideRetreat rom x v d ∧
    RetreatBand x v y u (a+1) b row ∧
    (a = 200 → b = 212 → n = 576 → d = 202 →
      120000 ≤ x 201 → x 201 < 120064 → 120064 ≤ x 202 → x 202 < 120128 →
      x 203 < 119904 → 0 ≤ u 203 → u 203 ≤ 15 →
      4096*row+1280 ≤ y 203 → y 203 + 8*u 203 < 4096*row+1408 →
      RecoveryContact rom x b ∨
        ∃ floorRow frac holding, 0 ≤ frac ∧ frac < 256 ∧
          MediumFlight (16*floorRow) holding (y 203-frac) (u 203))

theorem RetreatBand.schedule (code : PairCode rom) (loop : Side.Code rom) (column : ColumnCode rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s) (budget : PipeBudget x a b n)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (tail : PipeScroll.FullTail rom x a b n)
    (lo : a+1 ≤ d) (hi : d < b) (side : SideRetreat rom x v d)
    (band : RetreatBand x v y u (a+1) b row) :
    (a+2 ≤ d ∧ d+3 ≤ b ∧ a+11 ≤ b) ∧ ∃ i, Miss x v (a+1) b d i := by
  have limit := (tail.deep code.movement room short candidate budget opening left right far).1
  have time := (shortlist candidate opening).1
  have clock : 384*((b:Int)-a-1) + slip x a b ≤ 6048 := by
    have := (Speedrun.Warps.Skid.schedule candidate opening).2.1
    unfold slip
    omega
  have back := side.back code loop column
  have interior := back.interior steps start (by omega) (by omega) clock right far lo hi
    side.2.1 side.2.2.1
  refine ⟨interior,?_⟩
  apply Classical.byContradiction
  intro none
  have dense (t : Nat) (l : a+1 ≤ t) (h : t < b) (ne : t ≠ d) : LargeReset x v t := by
    apply Classical.byContradiction
    exact fun no ↦ none ⟨t,l,h,ne,no⟩
  have first := dense (a+1) (by omega) (by omega) (by omega)
  have last := dense (b-1) (by omega) (by omega) (by omega)
  have := (band.tight (by omega) (by omega) (by omega) first last).1
  omega

theorem SideBand.split (code : PairCode rom) (loop : Side.Code rom) (column : ColumnCode rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s) (budget : PipeBudget x a b n)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (check : SideBand rom x v a b n) : RetreatSplit rom x v a b n := by
  obtain ⟨tail,d,y,u,row,lo,hi,side,band,phase⟩ := check
  obtain ⟨interior,j,l,h,ne,no⟩ := band.schedule code loop column room short candidate
    opening budget left right far steps start tail lo hi side
  refine ⟨tail,d,lo,hi,.inl side,fun dense ↦ False.elim (no (dense j l h ne)),?_⟩
  intro i miss win
  obtain ⟨_,wall,l,h,l',h',stop,down,slow,bottom,top⟩ :=
    win.sideBand band interior side.2.1 miss
  rcases phase win.impact win.release win.finish wall l h l' h' stop down slow bottom top with
      hit | ⟨_,_,_,low,high,flight⟩
  · exact hit
  have := flight.eight low high down (by omega) bottom (by omega)
  unfold EightPhase at this
  omega

/-- An unaligned launch only needs a recovery probe if its height and
speed actually fit one of the six possible phases. -/
theorem SideBand.ofFraction (tail : PipeScroll.FullTail rom x a b n)
    (lo : a+1 ≤ d) (hi : d < b) (side : SideRetreat rom x v d)
    (band : RetreatBand x v y u (a+1) b row)
    (phase : a = 200 → b = 212 → n = 576 → d = 202 →
      120000 ≤ x 201 → x 201 < 120064 → 120064 ≤ x 202 → x 202 < 120128 →
      x 203 < 119904 → 0 ≤ u 203 → u 203 ≤ 15 →
      ∃ origin frac holding, MediumFlight origin holding (y 203-frac) (u 203) ∧
        (NinthPhase (256*origin + frac - 4096*row) (u 203) → RecoveryContact rom x b)) :
    SideBand rom x v a b n := by
  refine ⟨tail,d,y,u,row,lo,hi,side,band,?_⟩
  intro ha hb hn hd l h l' h' pos down slow low high
  obtain ⟨_,_,_,history,probe⟩ := phase ha hb hn hd l h l' h' pos down slow
  exact .inl (probe (history.ninthFraction down slow low high))

end Speedrun.Warps.Skid

namespace Speedrun.Warps.WorldStore
open Skid

/-- Use a side retreat directly in the contact classification for the
competitive room. The 21-move witness comes from the contender. -/
theorem sideBandContact (code : ContactCode rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (budget : PipeBudget x a b n)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (check : SideBand rom x v a b n) : ContactEvidence rom x a b n := by
  have split := check.split code.pair code.loop code.column room short candidate opening
    budget left right far steps start
  obtain ⟨_,_,_,_,_,_,_,_,r,g,trace,_⟩ := candidate.1
  exact .inr (.inr (.inr (.inr (.inl ⟨left,right,r,g,trace,
    fun near ↦ False.elim (by omega),fun _ ↦ ⟨v,f,start,steps,.inl split⟩⟩))))

/-- Necessary conditions for a side retreat on the same trajectory
and clocks as the global search. The medium history is optional. -/
theorem retreatNecessary (code : ContactCode rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (budget : PipeBudget x a b n)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (tail : PipeScroll.FullTail rom x a b n)
    (lo : a+1 ≤ d) (hi : d < b) (side : SideRetreat rom x v d)
    (band : RetreatBand x v y u (a+1) b row) :
    a = 200 ∧ b = 212 ∧ n = 576 ∧ d = 202 ∧
    120000 ≤ x 201 ∧ x 201 < 120064 ∧ 120064 ≤ x 202 ∧ x 202 < 120128 ∧
    x 203 < 119904 ∧ 0 ≤ u 203 ∧ u 203 ≤ 15 ∧
    Miss x v 201 212 202 201 ∧ (∀ t, 203 ≤ t → t ≤ 211 → LargeReset x v t) ∧
    ¬ RecoveryContact rom x b ∧
    ∀ origin frac holding, MediumFlight origin holding (y 203-frac) (u 203) →
      NinthPhase (256*origin + frac - 4096*row) (u 203) := by
  obtain ⟨interior,i,miss⟩ := band.schedule code.pair code.loop code.column room short candidate
    opening budget left right far steps start tail lo hi side
  have back := side.back code.pair code.loop code.column
  have win := back.window code.pair.movement room short candidate budget opening left right
    camera far tail steps start lo hi miss
  obtain ⟨im,dm,l,h,l',h',stop,down,slow,low,high⟩ := win.sideBand band interior side.2.1 miss
  refine ⟨win.impact,win.release,win.finish,dm,l,h,l',h',stop,down,slow,?_,?_,
    win.clear code.pair code.side candidate,
    fun _ _ _ history ↦ history.ninthFraction down slow low high⟩
  · simpa only [win.impact,win.release,im,dm,Nat.reduceAdd] using miss
  intro t startT endT
  have := win.impact
  have := win.release
  exact (win.others t (by omega) (by omega) (by omega) (by omega)).1

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.retreatNecessary

#print axioms Speedrun.Warps.Skid.SideBand.ofFraction
#print axioms Speedrun.Warps.WorldStore.sideBandContact

#print axioms Speedrun.Warps.Skid.MissWindow.sideBand
#print axioms Speedrun.Warps.Skid.SideBand.split
