import Speedrun.CornerHeight
import Speedrun.CornerJump

namespace Speedrun.Warps.Skid
open Selector

/-- Only the lowest launch can pass through the coin row. -/
def cornerMoves (base : Nat) := if base = 176 then 5 else 4

/-- A jump with speed left over from the previous move. Each rising
prefix supplies the raw gravity calls through the current head probe. -/
def CornerFlight (rom : ROM) (x : Nat → Int) (u : Nat → LowerState) (d b : Nat) :=
  (u d).mode = 0 ∧ x d < 475*256 ∧ StripCode rom ∧ CornerCode rom ∧
  ∃ (v : Nat → Int) (pickup : Nat), v 0 ≤ 3183 ∧
    ∀ k < cornerMoves (u d).y, d+k < b → (∀ j < k, (u (d+j+1)).vy.msb = true) →
      CornerCall (CornerHeight rom (u d).y k) rom (u d).y k pickup
        (x (d+k)) (x (d+k+1)) (v k) (v (k+1)) (u (d+k+1))

/-- At most one collision can be replaced by a pickup. Before that
move the speed is at most 3183, so a pickup can gain at most 224
subpixels. With the skipped retreat that costs 240 in the bound. -/
structure FlightBound (base k pickup : Nat) (origin x v : Int) : Prop where
  speed : v ≤ 3639
  reset : pickup+1 ≠ k → v ≤ 3183
  travel : x ≤ origin - 16*(k : Int) + (if base = 176 ∧ pickup < k then 240 else 0)
  small : base = 144 → 0 < k → v ≤ 255 ∧ x < 472*256 - 16*((k : Int)-1)

theorem FlightBound.advance (code : PairCode rom) (gravity : PlayerGravity rom)
    (brick : LowerHeadCode rom) (loop : Side.Code rom) (column : ColumnCode rom)
    (strip : StripCode rom) (corner : CornerCode rom)
    (row : base = 144 ∨ base = 160 ∨ base = 176)
    (prior : FlightBound base k pickup origin x v) (time : k < cornerMoves base)
    (start : origin < 475*256) (left : 469*256 ≤ x)
    (step : CornerCall (CornerHeight rom base k) rom base k pickup x stop v next out) :
    Resumed out ∨ (out.vy.msb = true ∧ FlightBound base (k+1) pickup origin stop next) := by
  obtain ⟨slow,reset,bound,small⟩ := prior
  unfold cornerMoves at time
  have height (h : Nat) (seen : CornerHeight rom base k h) :
      124 ≤ h ∧ h < base ∧ (k = 0 → h+4 = base ∨ h+5 = base) ∧
      (h < 128 → base = 144 ∧ k = 3) := by
    obtain ⟨lo,hi⟩ := seen.bounds code.jump gravity (by omega) (by omega)
      (by split at time <;> omega)
    refine ⟨by split at time <;> omega,hi,?_,by split at time <;> omega⟩
    intro eq
    subst k
    exact seen.first code.jump gravity (by omega) (by omega)
  have edge (eq : base = 144) (t : k = 3) : v ≤ 255 ∧ x < 472*256-32 := by
    have := small eq (by omega)
    omega
  rcases step.result code brick loop column strip corner row height edge left
      (by split at bound <;> omega) slow with done | ⟨moving,first,coin|side⟩
  · exact .inl done
  · obtain ⟨eq,baseEq,advance,retain⟩ := coin
    have := reset (by omega)
    right
    refine ⟨moving,by omega,by omega,?_,by omega⟩
    split at bound <;> split <;> omega
  obtain ⟨retreat,clear⟩ := side
  right
  refine ⟨moving,by omega,by omega,?_,?_⟩
  · split at bound <;> split <;> omega
  intro baseEq _
  by_cases zero : k = 0
  · have := first zero
    omega
  have := small baseEq (by omega)
  omega


theorem CornerFlight.returns (code : PairCode rom) (gravity : PlayerGravity rom)
    (brick : LowerHeadCode rom)
    (loop : Side.Code rom) (column : ColumnCode rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (start : a+1 ≤ i) (before : x i < 469*256) (walk : i ≤ d) (time : d < b)
    (after : ∀ t, d ≤ t → t ≤ b → 469*256 ≤ x t)
    (cap : ∀ t, i ≤ t → t < b → x (t+1)-x t ≤ 256)
    (initial : (u d).belowTop) (jump : CornerFlight rom x u d b) :
    ∃ l, d < l ∧ l ≤ b ∧ l ≤ d+5 ∧ x l < 477*256 ∧ Resumed (u l) := by
  obtain ⟨ground,near,strip,corner,v,pickup,slow,moves⟩ := jump
  have row := (initial.resolve_right (fun air ↦ air.1 ground)).2
  have length : cornerMoves (u d).y ≤ 5 := by unfold cornerMoves; split <;> omega
  apply Classical.byContradiction
  intro bad
  have live (k : Nat) (count : k ≤ cornerMoves (u d).y) (h : d+k ≤ b) :
      (∀ j < k, (u (d+j+1)).vy.msb = true) ∧
      FlightBound (u d).y k pickup (x d) (x (d+k)) (v k) := by
    induction k with
    | zero =>
      refine ⟨by intros; omega,by omega,fun _ ↦ slow,by simp,by simp⟩
    | succ k ih =>
      obtain ⟨prior,state⟩ := ih (by omega) (by omega)
      have path := moves k count (by omega) prior
      rcases state.advance code gravity brick loop column strip corner row count near
          (after _ (by omega) (by omega)) path with done | ⟨up,next⟩
      · have bound := state.travel
        have := cap (d+k) (by omega) (by omega)
        exact (bad ⟨d+k+1,by omega,by omega,by omega,by split at bound <;> omega,done⟩).elim
      refine ⟨?_,next⟩
      intro j hj
      by_cases eq : j = k
      · subst j; exact up
      exact prior j (by omega)
  have enough : d+cornerMoves (u d).y ≤ b := by
    apply Nat.le_of_not_gt
    intro short
    have r := (live (b-d) (by omega) (by omega)).2.travel
    rw [show d+(b-d) = b by omega] at r
    split at r <;> omega
  have loss := (live (cornerMoves (u d).y) (by omega) enough).2.travel
  have := windowLoss candidate opening left right far start before walk (by omega) enough cap
  unfold cornerMoves at loss this
  split at loss <;> split at loss <;> split at this <;> omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.CornerFlight.returns
