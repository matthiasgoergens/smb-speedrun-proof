import Speedrun.CornerFlight

namespace Speedrun.Warps.Skid
open Selector World11.Jump

/-- From the highest row the fifth move can clear the side probes.
Only trace the collision if it moves the player forward. -/
def FifthMove (rom : ROM) (x stop v : Int) :=
  ∃ raw w, JumpMotion rom x raw v w ∧ (raw < stop →
    (∃ s h, 72 ≤ h ∧ h < 184 ∧ SidePass rom raw stop (sideColumn s (raw/256).toNat h)) ∨
    ∃ c, ∃ vel : Nat → Int, vel 0 = World11.Jump.launch c ∧
      (∀ j < 5, vel (j+1) ≤ vel j + gravity c j) ∧ FootPass rom (vel 5))

theorem FifthMove.bound (code : PairCode rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (gate : FootGate rom)
    (left : 469*256 ≤ x) (right : x < 472*256) (slow : v ≤ 255)
    (path : FifthMove rom x stop v) : stop ≤ x+32 := by
  obtain ⟨raw,w,motion,contact⟩ := path
  obtain ⟨pos,gain,lo,_⟩ := motion.range code.movement left (by omega)
  apply Int.le_of_not_gt
  intro fast
  have push : raw < stop := by omega
  rcases contact push with ⟨s,h,low,high,side⟩ | ⟨c,vel,init,step,foot⟩
  · obtain ⟨_,fail⟩ := side.left code.wall loop push
    rw [column s _ h (by omega) (by omega) low high] at fail
    contradiction
  exact (Int.not_lt_of_ge (foot.down gate)) (risingEight c vel init step (by decide))

def RisingThrough (u : Nat → LowerState) (d k : Nat) :=
  ∀ j < k, (u (d+j+1)).vy.msb = true

theorem RisingThrough.next (prior : RisingThrough u d k)
    (up : (u (d+k+1)).vy.msb = true) : RisingThrough u d (k+1) := by
  intro j hj
  by_cases eq : j = k
  · subst j; exact up
  exact prior j (by omega)

/-- The sixth observation is needed only for a first-move pickup.
Horizontal speed at launch is unrestricted within the motion model. -/
structure ResetCalls (rom : ROM) (x : Nat → Int) (u : Nat → LowerState)
    (d b : Nat) (v : Nat → Int) (pickup : Nat) : Prop where
  start : (u d).mode = 0
  near : x d < 476*256
  strip : StripCode rom
  corner : CornerCode rom
  move : ∀ k < 6, (5 ≤ k → (u d).y = 176 ∧ pickup = 0) →
    ((u d).y = 144 → k < 4) → d+k < b → RisingThrough u d k →
    CornerCall (CornerHeight rom (u d).y k) rom (u d).y k pickup
      (x (d+k)) (x (d+k+1)) (v k) (v (k+1)) (u (d+k+1))
  last : (u d).y = 144 → d+4 < b → RisingThrough u d 4 →
    FifthMove rom (x (d+4)) (x (d+5)) (v 4)

def CornerReset (rom : ROM) (x : Nat → Int) (u : Nat → LowerState) (d b : Nat) :=
  ∃ v pickup, ResetCalls rom x u d b v pickup

private theorem resetHeight (code : PairCode rom) (gravity : PlayerGravity rom)
    (row : base = 144 ∨ base = 160 ∨ base = 176) (time : k < 6)
    (small : base = 144 → k < 4) (h : Nat) (seen : CornerHeight rom base k h) :
    124 ≤ h ∧ h < base ∧ (k = 0 → h+4 = base ∨ h+5 = base) ∧
      (h < 128 → base = 144 ∧ k = 3) := by
  obtain ⟨lo,hi⟩ := seen.six code.jump gravity (by omega) (by omega) time
  refine ⟨by omega,hi,?_,by omega⟩
  intro eq
  subst k
  exact seen.first code.jump gravity (by omega) (by omega)

def BackBefore (x : Nat → Int) (u : Nat → LowerState) (d b : Nat) :=
  ∃ l, d < l ∧ l ≤ b ∧ l ≤ d+6 ∧
    ((u l).belowTop ∨ (x l < 477*256 ∧ (u l).y = 128 ∧ (u l).mode = 0))

/-- The first wall handler clears positive speed. If the first
move collects the coin, the next rising move must use the wall. -/
theorem ResetCalls.first (code : PairCode rom) (gravity : PlayerGravity rom)
    (brick : LowerHeadCode rom) (loop : Side.Code rom) (column : ColumnCode rom)
    (calls : ResetCalls rom x u d b v pickup)
    (row : (u d).y = 144 ∨ (u d).y = 160 ∨ (u d).y = 176)
    (time : d < b) (far : 477*256 ≤ x b)
    (after : ∀ t, d ≤ t → t ≤ b → 469*256 ≤ x t)
    (cap : ∀ t, d ≤ t → t < b → x (t+1)-x t ≤ 640)
    (bad : ¬ BackBefore x u d b) :
    ∃ r : Nat, (r = 1 ∨ (r = 2 ∧ (u d).y = 176 ∧ pickup = 0)) ∧
      d+r ≤ b ∧ RisingThrough u d r ∧ v r ≤ 255 ∧ x (d+r) < 474*256 ∧
      ((u d).y = 144 → x (d+r) < 472*256) := by
  have beginRise : RisingThrough u d 0 := by intro j hj; omega
  have one := calls.move 0 (by decide) (by omega) (by omega) time beginRise
  have near := calls.near
  rcases one.general code brick loop column calls.strip calls.corner row
      (resetHeight code gravity row (by decide) (by omega)) (by omega)
      (after _ (by omega) (by omega)) near (.inl rfl) with done | ⟨up,left,kind⟩
  · exact (bad ⟨d+1,by omega,time,by omega,.inl (done.2 rfl)⟩).elim
  have early : x (d+1) < 472*256 := left rfl
  have rising := beginRise.next up
  rcases kind with ⟨coin,base,_⟩ | ⟨limit,_,reset⟩
  · have more : d+1 < b := by
      by_cases eq : d+1 = b
      · rw [← eq] at far; omega
      omega
    have two := calls.move 1 (by decide) (by omega) (by omega) more rising
    have stepCap : x (d+2)-x (d+1) ≤ 640 := cap (d+1) (by omega) more
    rcases two.general code brick loop column calls.strip calls.corner row
        (resetHeight code gravity row (by decide) (by omega)) (by omega)
        (after _ (by omega) (by omega)) (by omega) (by omega) with done | ⟨up,_,kind⟩
    · apply (bad ?_).elim
      refine ⟨d+2,by omega,more,by omega,?_⟩
      exact done.1.imp_right (fun ground ↦ ⟨by omega,ground⟩)
    rcases kind with ⟨again,_⟩ | ⟨limit,_,reset⟩
    · omega
    change x (d+2) ≤ x (d+1)+384 at limit
    exact ⟨2,.inr ⟨rfl,base,coin⟩,more,rising.next up,reset,by omega,by omega⟩
  exact ⟨1,.inl rfl,time,rising,reset,by omega,by omega⟩

structure CornerRetreat (base r j pickup : Nat) (origin x v : Int) : Prop where
  slow : v ≤ 711
  clear : pickup+1 ≠ r+j → v ≤ 255
  travel : x ≤ origin - 16*(j : Int) + (if base = 176 ∧ pickup < r+j then 48 else 0)
  high : base = 144 → v ≤ 255

theorem CornerRetreat.advance (code : PairCode rom) (gravity : PlayerGravity rom)
    (brick : LowerHeadCode rom) (loop : Side.Code rom) (column : ColumnCode rom)
    (strip : StripCode rom) (corner : CornerCode rom)
    (row : base = 144 ∨ base = 160 ∨ base = 176)
    (first : r = 1 ∨ (r = 2 ∧ base = 176 ∧ pickup = 0))
    (near : origin < 474*256) (short : base = 144 → origin < 472*256)
    (time : j < 4) (small : base = 144 → j < 3)
    (prior : CornerRetreat base r j pickup origin x v) (left : 469*256 ≤ x)
    (path : CornerCall (CornerHeight rom base (r+j)) rom base (r+j) pickup x stop v next out) :
    Resumed out ∨ (out.vy.msb = true ∧ CornerRetreat base r (j+1) pickup origin stop next) := by
  obtain ⟨slow,clear,bound,high⟩ := prior
  have edge (eq : base = 144) (t : r+j = 3) : v ≤ 255 ∧ x < 472*256-32 := by
    have := short eq
    split at bound <;> omega
  rcases path.result code brick loop column strip corner row
      (resetHeight code gravity row (by omega) (by omega)) edge left
      (by split at bound <;> omega) (by omega) with done | ⟨moving,_,coin|side⟩
  · exact .inl done
  · obtain ⟨eq,baseEq,advance,retain⟩ := coin
    have := clear (by omega)
    right
    refine ⟨moving,by omega,by omega,?_,by omega⟩
    split at bound <;> split <;> omega
  obtain ⟨retreat,reset⟩ := side
  right
  refine ⟨moving,by omega,fun _ ↦ reset,?_,fun _ ↦ reset⟩
  split at bound <;> split <;> omega

/-- Allow the prefix through the reset and the suffix after four
more moves a combined 16 extra subpixels. Only needed if the jump
is still rising three moves after the reset. -/
def OuterProgress (x : Nat → Int) (u : Nat → LowerState) (i d b : Nat) :=
  ∀ r : Nat, (r = 1 ∨ (r = 2 ∧ (u d).y = 176)) → d+r+4 ≤ b →
    RisingThrough u d (r+3) →
    x (d+r)-x i + (x b-x (d+r+4)) ≤ 256*((b : Int)-i-4)+16

/-- Count the loss from the first collision that resets speed, even
if the launch or a pickup before that collision makes rapid progress. -/
theorem CornerReset.aggregate (code : PairCode rom) (gravity : PlayerGravity rom)
    (brick : LowerHeadCode rom) (loop : Side.Code rom) (column : ColumnCode rom)
    (gate : FootGate rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (start : a+1 ≤ i) (before : x i < 469*256) (walk : i ≤ d) (time : d < b)
    (after : ∀ t, d ≤ t → t ≤ b → 469*256 ≤ x t)
    (outside : OuterProgress x u i d b)
    (initial : (u d).belowTop) (jump : CornerReset rom x u d b) :
    BackBefore x u d b := by
  have cap (t : Nat) (_ : i ≤ t) (h : t < b) : x (t+1)-x t ≤ 640 := by
    have := candidate.2.2.2 t h
    omega
  obtain ⟨v,pickup,calls⟩ := jump
  have row := (initial.resolve_right (fun air ↦ air.1 calls.start)).2
  apply Classical.byContradiction
  intro bad
  obtain ⟨r,first,early,rising,reset,near,short⟩ :=
    calls.first code gravity brick loop column row time far after
      (fun t l h ↦ cap t (by omega) h) bad
  have live (j : Nat) (count : j ≤ 4) (small : (u d).y = 144 → j ≤ 3)
      (h : d+r+j ≤ b) :
      RisingThrough u d (r+j) ∧
      CornerRetreat (u d).y r j pickup (x (d+r)) (x (d+r+j)) (v (r+j)) := by
    induction j with
    | zero =>
      simp only [Nat.add_zero]
      refine ⟨rising,by omega,fun _ ↦ reset,?_,fun _ ↦ reset⟩
      split <;> omega
    | succ j ih =>
      obtain ⟨prior,state⟩ := ih (by omega) (by omega) (by omega)
      have path := calls.move (r+j) (by omega) (by omega) (by omega) (by omega) prior
      rw [← Nat.add_assoc d r j] at path
      rcases state.advance code gravity brick loop column calls.strip calls.corner row
          first near short count small (after _ (by omega) (by omega)) path with done | ⟨up,next⟩
      · have bound := state.travel
        have := cap (d+r+j) (by omega) (by omega)
        apply (bad ?_).elim
        refine ⟨d+r+j+1,by omega,by omega,by omega,?_⟩
        exact done.imp_right (fun ground ↦ ⟨by split at bound <;> omega,ground⟩)
      rw [Nat.add_assoc d r j] at up
      exact ⟨prior.next up,next⟩
  have enough : d+r+4 ≤ b := by
    apply Nat.le_of_not_gt
    intro late
    have bound := (live (b-(d+r)) (by omega) (by omega) (by omega)).2.travel
    rw [show d+r+(b-(d+r)) = b by omega] at bound
    split at bound <;> omega
  have active := (live 3 (by omega) (by omega) (by omega)).1
  have loss : 256*((↑(d+r+4) : Int)-↑(d+r)) - (x (d+r+4)-x (d+r)) < 1040 := by
    have := outside r (by omega) enough active
    have := lastCrossingLoss candidate opening left right far start before
    omega
  by_cases top : (u d).y = 144
  · have eq : r = 1 := by omega
    subst r
    obtain ⟨up,state⟩ := live 3 (by omega) (by omega) (by omega)
    have bound := state.travel
    rw [ite_eq_right (by omega)] at bound
    change x (d+4) ≤ x (d+1) - 16*(3 : Int) + 0 at bound
    change 256*((↑(d+5) : Int)-↑(d+1)) - (x (d+5)-x (d+1)) < 1040 at loss
    have launch := short top
    have tail := calls.last top (by omega) up
    have := tail.bound code loop column gate (after _ (by omega) (by omega))
      (by omega) (state.high top)
    omega
  have bound := (live 4 (by omega) (by omega) enough).2.travel
  split at bound <;> omega

theorem OuterProgress.ofCap (walk : i ≤ d)
    (cap : ∀ t, i ≤ t → t < b → x (t+1)-x t ≤ 256) : OuterProgress x u i d b := by
  intro r _ time _
  have travel (l j : Nat) (first : i ≤ l) (le : l ≤ j) (h : j ≤ b) :
      x j - x l ≤ 256*((j : Int)-l) := by
    induction le with
    | refl => omega
    | @step j le ih =>
      change l ≤ j at le
      have := ih (by omega)
      have := cap j (by omega) h
      rw [Nat.succ_eq_add_one]
      omega
  have := travel i (d+r) (by omega) (by omega) (by omega)
  have := travel (d+r+4) b (by omega) time (by omega)
  omega

theorem CornerReset.returns (code : PairCode rom) (gravity : PlayerGravity rom)
    (brick : LowerHeadCode rom) (loop : Side.Code rom) (column : ColumnCode rom)
    (gate : FootGate rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (start : a+1 ≤ i) (before : x i < 469*256) (walk : i ≤ d) (time : d < b)
    (after : ∀ t, d ≤ t → t ≤ b → 469*256 ≤ x t)
    (cap : ∀ t, i ≤ t → t < b → x (t+1)-x t ≤ 256)
    (initial : (u d).belowTop) (jump : CornerReset rom x u d b) :
    BackBefore x u d b := by
  exact jump.aggregate code gravity brick loop column gate candidate opening left right far
    start before walk time after (.ofCap walk cap) initial

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.CornerReset.aggregate
#print axioms Speedrun.Warps.Skid.CornerReset.returns
