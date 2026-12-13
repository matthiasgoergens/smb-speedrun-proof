import Speedrun.BandLanding

namespace Speedrun.Warps.Skid
open Selector NES World11.Bonus

/-- Start at the last point below a threshold. Earlier reversals
and pauses can be arbitrary. -/
private theorem lastBelow {x : Nat → Int} {a b : Nat} {z : Int}
    (time : a ≤ b) (start : x a < z) :
    ∃ i, a ≤ i ∧ i ≤ b ∧ x i < z ∧ ∀ j, i < j → j ≤ b → z ≤ x j := by
  induction time with
  | refl => exact ⟨a,by omega,by omega,start,by intros; omega⟩
  | @step b time ih =>
    by_cases low : x (b+1) < z
    · exact ⟨b+1,by omega,by omega,low,by intros; omega⟩
    obtain ⟨i,l,h,v,after⟩ := ih
    refine ⟨i,l,by omega,v,?_⟩
    intro j first last
    by_cases eq : j = b+1
    · rw [eq]; omega
    exact after j first (by omega)

private theorem descending {a i j hold delay : Nat} (start : a+1 ≤ i)
    (down : 0 ≤ (flightPhase hold delay a i).v) (time : i ≤ j) :
    (flightPhase hold delay a i).y ≤ (flightPhase hold delay a j).y ∧
    0 ≤ (flightPhase hold delay a j).v ∧ (i < j → 0 < (flightPhase hold delay a j).v) := by
  induction time with
  | refl => exact ⟨by omega,down,by omega⟩
  | @step j time ih =>
    change i ≤ j at time
    rw [Nat.succ_eq_add_one,show flightPhase hold delay a (j+1) =
        (flightPhase hold delay a j).step by
      unfold flightPhase
      rw [show delay+(j+1-(a+1)) = delay+(j-(a+1))+1 by omega,Flight.after_add]
      rfl]
    simp only [Flight.step]
    repeat' split <;> omega

/-- Only ask for a landing observation when the crossing is between
two gains and the exit pixel is in the tested part of the wall. -/
structure FootFlight (rom : ROM) (x : Nat → Int) (a b hold delay : Nat) (offset : Int) : Prop where
  advance : ∀ i, a+1 ≤ i → i < b → x i < x (i+1) →
    min (x b - 1792) (469*256) ≤ x (i+1) →
    let s := flightPhase hold delay a i
    0 ≤ s.v ∧ 1280 ≤ (256*offset+s.y)%4096 ∧
      117*256 ≤ 256*offset+s.y ∧ 256*offset+s.y < 176*256
  pause : ∀ i t j, a+1 ≤ i → i < t → t < j → j < b →
    x i < x (i+1) → x j < x (j+1) → x (t+1) ≤ x t →
    min (x b - 1792) (469*256) ≤ x (i+1) →
    469*256 ≤ x (t+1) → x (t+1) < 483*256 →
    let s := flightPhase hold delay a t
    (256*offset+s.y)%4096 < 1280 →
      LandingTrace rom (x (t+1)) (256*offset+s.y) s.v

private theorem fallSpeed {a i j hold delay : Nat} (hi : hold ≤ 32) (start : a+1 ≤ i)
    (down : 0 ≤ (flightPhase hold delay a i).v) (time : i ≤ j) :
    min 512 (144*((j : Int)-i)) ≤ (flightPhase hold delay a j).v ∧
    ((flightPhase hold delay a j).v < 512 →
      (flightPhase hold delay a j).y ≤ (flightPhase hold delay a i).y + 367*((j : Int)-i)) := by
  induction time with
  | refl => omega
  | @step j l ih =>
    change i ≤ j at l
    have exp : (flightPhase hold delay a j).hold = 0 ∨
        (flightPhase hold delay a j).v + 40*((flightPhase hold delay a j).hold : Int) ≤ 0 :=
      fastExpired hi _
    have clear : (flightPhase hold delay a j).hold = 0 := by omega
    rw [Nat.succ_eq_add_one,show flightPhase hold delay a (j+1) =
        (flightPhase hold delay a j).step by
      unfold flightPhase
      rw [show delay+(j+1-(a+1)) = delay+(j-(a+1))+1 by omega,Flight.after_add]
      rfl]
    simp only [Flight.step,clear,↓reduceIte]
    split <;> omega

/-- Crossing a landing window between gains forces a visit below 469.
Reaching a later foot band requires a speed of at least 512. -/
private theorem escape (floor : BandCode rom)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (lo : 1 ≤ hold) (hi : hold ≤ 32) (flight : FootFlight rom x a b hold delay offset)
    (r width : Nat) (beginning : a+1 ≤ r) (time : r ≤ b)
    (enough : width = 7 ∨ width = 4 ∧ ∀ j, r ≤ j →
      1280 ≤ (256*offset+(flightPhase hold delay a j).y)%4096 →
        512 ≤ (flightPhase hold delay a j).v)
    (z : Int) (prior : x r < z) (right : z ≤ 476*256)
    (eligible : min (x b - 1792) (469*256) ≤ z)
    (far : z + 256*(width : Int) ≤ x b) :
    ∃ u, a+1 ≤ u ∧ u < b ∧ z ≤ x u ∧ x u < 469*256 ∧
      ∀ j, u ≤ j → 1280 ≤ (256*offset+(flightPhase hold delay a j).y)%4096 →
        512 ≤ (flightPhase hold delay a j).v := by
  obtain ⟨i,initial,finish,low,after⟩ := lastBelow time prior
  have start : a+1 ≤ i := by omega
  have len : width ≤ 7 := by omega
  have bound (t : Nat) (l : i ≤ t) (h : t ≤ b) :
      x t ≤ x i + 256*((t : Int)-i) := by
    induction l with
    | refl => omega
    | @step t l ih =>
      change i ≤ t at l
      have := ih (by omega)
      have := cap t (by omega) h
      rw [Nat.succ_eq_add_one]
      omega
  have := bound b finish (by omega)
  have first : x i < x (i+1) := by have := after (i+1) (by omega) (by omega); omega
  have visible (p : Nat) (l : i ≤ p) (h : p < b) :
      min (x b - 1792) (469*256) ≤ x (p+1) :=
    Int.le_trans eligible (after (p+1) (by omega) h)
  obtain ⟨down,band,bottom,_⟩ := flight.advance i start (by omega) first
    (visible i (by omega) (by omega))
  obtain ⟨k,next,limit,window⟩ :=
    launchCrossesWithin lo hi delay offset (i-(a+1)) down band width
      (enough.imp_right fun h ↦ ⟨h.1,h.2 i initial band⟩)
  let t := a+1+k
  have gap : i < t ∧ t ≤ i+width := by unfold t; omega
  have cross : (256*offset+(flightPhase hold delay a t).y)%4096 < 1280 := by
    unfold flightPhase
    rwa [show t-(a+1) = k by unfold t; omega]
  have stuck : x (t+1) ≤ x t := by
    apply Int.le_of_not_gt
    intro adv
    have := (flight.advance t (by omega) (by omega) adv (visible t (by omega) (by omega))).2.1
    omega
  have := bound t (by omega) (by omega)
  have later : ∃ j, t < j ∧ j < b ∧ x j < x (j+1) := by
    apply Classical.byContradiction
    intro none
    have stay (j : Nat) (l : t+1 ≤ j) (h : j ≤ b) : x j ≤ x (t+1) := by
      induction l with
      | refl => omega
      | @step j l ih =>
        have := ih (by omega)
        have : x (j+1) ≤ x j := Int.le_of_not_gt (fun adv ↦ none ⟨j,l,h,adv⟩)
        rw [Nat.succ_eq_add_one]
        omega
    have := stay b (by omega) (by omega)
    omega
  obtain ⟨j,mid,last,adv⟩ := later
  have top := (flight.advance j (by omega) last adv (visible j (by omega) last)).2.2.2
  have left := after (t+1) (by omega) (by omega)
  refine ⟨t+1,by omega,by omega,left,?_,fun q h inside ↦ ?_⟩
  · apply Int.lt_of_not_ge
    intro inside
    have obs := flight.pause i t j start gap.1 mid last first adv stuck
      (visible i (by omega) (by omega)) inside (by omega) cross
    obtain ⟨y,v,pos⟩ := descending start down (Nat.le_of_lt gap.1)
    have := (descending (by omega) v (Nat.le_of_lt mid)).1
    have := obs.stop floor inside (by omega) (by omega) (by omega) cross
    have := pos gap.1
    omega
  have := fallSpeed hi start down (j := q) (by omega)
  obtain ⟨before,speed,_⟩ := descending start down (Nat.le_of_lt gap.1)
  have := (descending (by omega) speed (Nat.le_of_lt h)).1
  omega

/-- Apply the crossing test twice. The second time the faster fall
only permits four advances before another landing opportunity. -/
theorem releaseBelow473 (floor : BandCode rom) (target : FreezeSearch.Target x a b)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (right : x (a+1) < 476*256) (lo : 1 ≤ hold) (hi : hold ≤ 32)
    (flight : FootFlight rom x a b hold delay offset) : x b < 473*256 := by
  apply Int.lt_of_not_ge
  intro far
  obtain ⟨_,_,length,_,gain,_⟩ := target
  obtain ⟨u,start,last,_,left,fast⟩ := escape floor cap lo hi flight (a+1) 7
    (by omega) (by omega) (.inl rfl) (min (x b - 1792) (476*256))
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨_,_,_,_,_,_⟩ := escape floor cap lo hi flight u 4 start (by omega)
    (.inr ⟨rfl,fast⟩) (469*256) left (by omega) (by omega) (by omega)
  omega

/-- A single-flight contender must include an advance that finishes
before pixel 469, even if it first backs away from the wall. -/
theorem earlyGain (floor : BandCode rom) (target : FreezeSearch.Target x a b)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1) - x i ≤ 256)
    (right : x (a+1) < 476*256) (lo : 1 ≤ hold) (hi : hold ≤ 32)
    (flight : FootFlight rom x a b hold delay offset) :
    x (a+1) < 465*256 ∧ ∃ i, a+1 ≤ i ∧ i < b ∧ x i < x (i+1) ∧
      x i ≤ x (a+1) ∧ x (i+1) < 469*256 := by
  have finish := releaseBelow473 floor target cap right lo hi flight
  obtain ⟨_,_,duration,_,gain,_,lead,_,v,f,r,_⟩ := target
  have := (Offsets.pairedRecovery r).1
  obtain ⟨i,j,start,gap,last,pos,one,_⟩ := separated (k := 7) cap (by omega) (by omega)
  have := cap i start (by omega)
  exact ⟨by omega,i,start,by omega,one,pos,by omega⟩

/-- Observe whether either foot reads a nonzero tile after head processing.
Only the left column is initialised. -/
def touches (rom : ROM) (s : CPU) (pixel y : Nat) :=
  let a := ((s.store 0x6d 1).store 0x86 (BitVec.ofNat 8 (pixel-256))).store 0xeb 14
  let b := (a.store 0xce (BitVec.ofNat 8 y)).store (leftCell y) 0
  leftFoot rom b fun l ↦ rightFoot rom l fun r ↦ l.a != 0 || r.a != 0

def ClearFeet (rom : ROM) :=
  ∀ s pixel y, 461 ≤ pixel → pixel < 468 → FootBand y → touches rom s pixel y = false

/-- A foot correction on the first solid column. The probe position,
side and speed range are inputs, the post-collision X is checked. -/
def ColumnPush (rom : ROM) (finish : Int) :=
  ∃ (s t : CPU) (pixel y : Nat), 461 ≤ pixel ∧ pixel < 484 ∧
    coord s.ram / 256 = pixel ∧ FootBand y ∧ touches rom t pixel y = true ∧
    -40 ≤ signedByte (velocity s.ram).speed ∧ (velocity s.ram).units ≤ 255 ∧
    check rom (fun m ↦ decide (coord m = finish)) 36 0xdf4b (s.store 0 2) = true

theorem ColumnPush.bound {finish : Int} (wall : ImpedeBlock rom) (empty : ClearFeet rom)
    (push : ColumnPush rom finish) :
    469*256 ≤ finish := by
  obtain ⟨s,t,pixel,y,lo,hi,atWall,band,touched,range,slow,seen⟩ := push
  have : 468 ≤ pixel := by
    apply Nat.le_of_not_gt
    intro below
    rw [empty t pixel y lo below band] at touched
    contradiction
  have eq := left_push wall s range slow (fun p _ _ ↦ decide (p = finish))
  rw [eq] at seen
  have := of_decide_eq_true seen
  omega

/-- No constraint on which direction or collision produced the gains.
The recovery itself only needs the camera target's assumptions. -/
def ColumnFlight (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  465*256 ≤ x (a+1) ∧ x (a+1) < 476*256 ∧
  (∀ i, a+1 ≤ i → i < b → DriftCall rom (x i) (x (i+1))) ∧
  ∃ hold delay offset, 1 ≤ hold ∧ hold ≤ 32 ∧ FootFlight rom x a b hold delay offset

theorem noColumnFlight (code : MotionCode rom)
    (index : Index.Code rom bg hs pcs) (floor : BandCode rom)
    (target : FreezeSearch.Target x a b) : ¬ ColumnFlight rom x a b := by
  rintro ⟨left,right,calls,hold,delay,offset,lo,hi,flight⟩
  have := (earlyGain floor target (fun i l h ↦ (calls i l h).cap code index)
    right lo hi flight).1
  omega

theorem columnRooms (code : MotionCode rom)
    (index : Index.Code rom bg hs pcs) (floor : BandCode rom)
    (path : FourTwo.Search ticks count x)
    (cover : count = 1 → ∀ a b, 50 ≤ a → b+21+6+475 ≤ ticks →
      FourTwo.Contender x a b → ColumnFlight rom x a b ∨ FreezeSearch.Protected x b) :
    FourTwo.Rooms ticks := by
  refine .inr (.inl ⟨count,x,path,?_⟩)
  intro one a b start last candidate
  exact (cover one a b start last candidate).resolve_left
    (noColumnFlight code index floor candidate.1)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.releaseBelow473
#print axioms Speedrun.Warps.Skid.earlyGain
#print axioms Speedrun.Warps.Skid.columnRooms
