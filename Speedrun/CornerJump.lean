import Speedrun.JumpSide

namespace Speedrun.Warps.Skid
open Selector NES

/-- Evidence for a single update while the lower jump is still rising.
The input can change on each update. A single pickup can bypass the
side check. If the head stops the rise, follow the landing branch
or record the airborne output of the foot probe. -/
def CornerCall (height : Nat → Prop) (rom : ROM) (base k pickup : Nat) (x stop v next : Int)
    (out : LowerState) :=
  ∃ (raw w : Int) (h : Nat) (head : Byte),
    JumpMotion rom x raw v w ∧ height h ∧
    (k = 0 → 472*256 ≤ raw → LowerHead rom (raw/256).toNat base h head) ∧
    (h < 128 → raw < 472*256 → ∃ s : CPU, (s.ram 0x9f).msb = true ∧
      emptyHead rom s (raw/256).toNat h (fun a ↦ a == head) = true) ∧
    (head.msb = true →
      out.vy.msb = true ∧
      ((pickup = k ∧ 160 ≤ h ∧ stop ≤ raw ∧ next ≤ w) ∨
        JumpSide rom raw w stop next h)) ∧
    (head.msb = false →
      (h%16 < 5 → Snapped rom h out.y out.mode) ∧
      (5 ≤ h%16 → out.y = h ∧ out.mode ≠ 0 ∧ out.vy = head))

def CornerStep (rom : ROM) (base k pickup : Nat) (x stop v next : Int)
    (out : LowerState) :=
  CornerCall (fun h ↦ base ≤ h + 5*(k+1) ∧ h < base ∧ (k = 0 → NextAir rom base 0 h))
    rom base k pickup x stop v next out

def CornerJump (rom : ROM) (x : Nat → Int) (u : Nat → LowerState) (d b : Nat) :=
  (u d).mode = 0 ∧ x d ≤ 473*256 ∧ StripCode rom ∧ CornerCode rom ∧
  ∃ (v : Nat → Int) (pickup : Nat), v 0 ≤ 255 ∧
    ∀ k < 4, d+k < b → (∀ j < k, (u (d+j+1)).vy.msb = true) →
      CornerStep rom (u d).y k pickup (x (d+k)) (x (d+k+1)) (v k) (v (k+1)) (u (d+k+1))

/-- Net travel relative to a retreat of one speed byte per move.
A pickup can replace one retreat with a gain of up to 32 subpixels. -/
structure Retreat (base k pickup : Nat) (origin x v : Int) : Prop where
  speed : v ≤ 711
  reset : pickup+1 ≠ k → v ≤ 255
  travel : x ≤ origin - 16*(k : Int) + (if pickup < k then 48 else 0)
  small : base = 144 → v ≤ 255 ∧ (0 < k → x < 472*256 - 16*((k : Int)-1))

def Resumed (out : LowerState) :=
  out.belowTop ∨ (out.y = 128 ∧ out.mode = 0)

theorem CornerCall.general {evidence : Nat → Prop} (code : PairCode rom) (brick : LowerHeadCode rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (strip : StripCode rom)
    (corner : CornerCode rom) (row : base = 144 ∨ base = 160 ∨ base = 176)
    (height : ∀ h, evidence h → 124 ≤ h ∧ h < base ∧
      (k = 0 → h+4 = base ∨ h+5 = base) ∧ (h < 128 → base = 144 ∧ k = 3))
    (edge : base = 144 → k = 3 → v ≤ 255 ∧ x < 472*256-32)
    (left : 469*256 ≤ x) (right : x < 476*256) (safe : k = 0 ∨ x < 475*256 ∨ v ≤ 3639)
    (step : CornerCall evidence rom base k pickup x stop v next out) :
    (Resumed out ∧ (k = 0 → out.belowTop)) ∨ (out.vy.msb = true ∧ (k = 0 → stop < 472*256) ∧
      ((pickup = k ∧ base = 176 ∧ stop ≤ x + 16*((max v 0 + 456)/256) ∧
        next ≤ max v 0 + 456) ∨ (stop ≤ x+384 ∧ (v ≤ 3639 → stop ≤ x-16) ∧ next ≤ 255))) := by
  obtain ⟨raw,w,h,head,motion,seen,hit,empty,rise,fall⟩ := step
  obtain ⟨bottom,high,jump,aboveCond⟩ := height h seen
  obtain ⟨pos,gain,lo,hi⟩ := motion.range code.movement left right
  cases sign : head.msb with
  | false =>
    have low : 128 ≤ h := by
      apply Nat.le_of_not_gt
      intro above
      have short : raw < 472*256 := by
        obtain ⟨baseEq,time⟩ := aboveCond above
        have := edge baseEq time
        omega
      have := cornerRise corner (by omega) (by omega) (by omega) above (empty above short)
      simp [sign] at this
    have cap : h ≤ 175 := by omega
    obtain ⟨snap,keep⟩ := fall sign
    left
    by_cases land : h%16 < 5
    · obtain ⟨_,height,mode⟩ := (snap land).result code.snap
      by_cases top : out.y = 128
      · refine ⟨.inr ⟨top,mode⟩,?_⟩
        intro eq
        have := jump eq
        omega
      have below : out.belowTop := .inl ⟨mode,by omega⟩
      exact ⟨.inl below,fun _ ↦ below⟩
    obtain ⟨eq,air,vy⟩ := keep (by omega)
    have below : out.belowTop := .inr ⟨air,by omega,by omega,vy ▸ sign⟩
    exact ⟨.inl below,fun _ ↦ below⟩
  | true =>
    have first : k = 0 → raw < 472*256 := by
      intro zero
      apply Int.lt_of_not_ge
      intro far
      have height := jump zero
      have := (hit zero far).stopped brick (by omega) (by omega) row height
      simp [sign] at this
    obtain ⟨moving,coin|side⟩ := rise sign
    · obtain ⟨eq,coin,advance,retain⟩ := coin
      exact .inr ⟨moving,by omega,.inl ⟨eq,by omega,by omega,by omega⟩⟩
    obtain ⟨push,limit,retreat,reset⟩ :=
      side.reset code.wall loop column strip (by omega) (by omega) pos lo (by omega)
    exact .inr ⟨moving,by omega,.inr ⟨limit hi,fun h ↦ retreat (by omega),reset⟩⟩

theorem CornerCall.result {evidence : Nat → Prop} (code : PairCode rom) (brick : LowerHeadCode rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (strip : StripCode rom)
    (corner : CornerCode rom) (row : base = 144 ∨ base = 160 ∨ base = 176)
    (height : ∀ h, evidence h → 124 ≤ h ∧ h < base ∧
      (k = 0 → h+4 = base ∨ h+5 = base) ∧ (h < 128 → base = 144 ∧ k = 3))
    (edge : base = 144 → k = 3 → v ≤ 255 ∧ x < 472*256-32)
    (left : 469*256 ≤ x) (right : x < 476*256) (slow : v ≤ 3639)
    (step : CornerCall evidence rom base k pickup x stop v next out) :
    Resumed out ∨ (out.vy.msb = true ∧ (k = 0 → stop < 472*256) ∧
      ((pickup = k ∧ base = 176 ∧ stop ≤ x + 16*((max v 0 + 456)/256) ∧
        next ≤ max v 0 + 456) ∨ (stop ≤ x-16 ∧ next ≤ 255))) := by
  rcases step.general code brick loop column strip corner row height edge left right
      (.inr (.inr slow)) with ⟨done,_⟩ | ⟨moving,first,coin|⟨_,retreat,reset⟩⟩
  · exact .inl done
  · exact .inr ⟨moving,first,.inl coin⟩
  exact .inr ⟨moving,first,.inr ⟨retreat slow,reset⟩⟩

set_option maxHeartbeats 800000 in
theorem CornerStep.advance (code : PairCode rom) (brick : LowerHeadCode rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (strip : StripCode rom)
    (corner : CornerCode rom) (row : base = 144 ∨ base = 160 ∨ base = 176)
    (prior : Retreat base k pickup origin x v) (time : k < 4)
    (start : origin ≤ 473*256) (left : 469*256 ≤ x)
    (step : CornerStep rom base k pickup x stop v next out) :
    Resumed out ∨ (out.vy.msb = true ∧ Retreat base (k+1) pickup origin stop next) := by
  obtain ⟨slow,reset,bound,small⟩ := prior
  rcases step.result code brick loop column strip corner row
      (fun h ⟨low,high,jump⟩ ↦ ⟨by omega,high,
        fun eq ↦ (jump eq).height code.jump code.gravity (by omega),by omega⟩)
      (fun eq t ↦ ⟨(small eq).1,by have := (small eq).2 (by omega); omega⟩)
      left (by split at bound <;> omega) (by omega) with done | ⟨moving,first,coin|side⟩
  · exact .inl done
  · obtain ⟨eq,baseEq,advance,retain⟩ := coin
    have := reset (by omega)
    right
    refine ⟨moving,by omega,by omega,?_,by omega⟩
    split at bound <;> split <;> omega
  obtain ⟨retreat,clear⟩ := side
  right
  refine ⟨moving,by omega,fun _ ↦ clear,?_,?_⟩
  · split at bound <;> split <;> omega
  intro baseEq
  refine ⟨clear,fun _ ↦ ?_⟩
  by_cases zero : k = 0
  · have := first zero
    omega
  have := (small baseEq).2 (by omega)
  omega

/-- A fourth consecutive retreat would exceed the entire loss budget,
even allowing one pickup. A shorter prefix cannot reach release. -/
theorem CornerJump.returns (code : PairCode rom) (brick : LowerHeadCode rom)
    (loop : Side.Code rom) (column : ColumnCode rom)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (start : a+1 ≤ i) (before : x i < 469*256) (walk : i ≤ d) (time : d < b)
    (after : ∀ t, d ≤ t → t ≤ b → 469*256 ≤ x t)
    (cap : ∀ t, i ≤ t → t < b → x (t+1)-x t ≤ 256)
    (initial : (u d).belowTop) (jump : CornerJump rom x u d b) :
    ∃ l, d < l ∧ l ≤ b ∧ l ≤ d+4 ∧ x l < 477*256 ∧ Resumed (u l) := by
  obtain ⟨ground,near,strip,corner,v,pickup,slow,moves⟩ := jump
  have row := (initial.resolve_right (fun air ↦ air.1 ground)).2
  apply Classical.byContradiction
  intro bad
  have live (k : Nat) (count : k ≤ 4) (h : d+k ≤ b) :
      (∀ j < k, (u (d+j+1)).vy.msb = true) ∧
      Retreat (u d).y k pickup (x d) (x (d+k)) (v k) := by
    induction k with
    | zero =>
      refine ⟨by intros; omega,by omega,fun _ ↦ slow,by simp,fun _ ↦ ⟨slow,by simp⟩⟩
    | succ k ih =>
      obtain ⟨prior,state⟩ := ih (by omega) (by omega)
      have path := moves k count (by omega) prior
      rcases path.advance code brick loop column strip corner row state count near
          (after _ (by omega) (by omega)) with done | ⟨up,next⟩
      · have bound := state.travel
        have := cap (d+k) (by omega) (by omega)
        exact (bad ⟨d+k+1,by omega,by omega,by omega,by split at bound <;> omega,done⟩).elim
      refine ⟨?_,next⟩
      intro j hj
      by_cases eq : j = k
      · subst j; exact up
      exact prior j (by omega)
  have enough : d+4 ≤ b := by
    apply Nat.le_of_not_gt
    intro short
    have r := (live (b-d) (by omega) (by omega)).2.travel
    rw [show d+(b-d) = b by omega] at r
    split at r <;> omega
  have loss := (live 4 (by omega) enough).2.travel
  have := windowLoss candidate opening left right far start before walk (by omega) enough cap
  split at loss <;> omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.CornerStep.advance
#print axioms Speedrun.Warps.Skid.CornerJump.returns
