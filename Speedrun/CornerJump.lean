import Speedrun.JumpSide

namespace Speedrun.Warps.Skid
open Selector NES

/-- Evidence for a single update while the lower jump is still rising.
The input can change on each update. A single pickup can bypass the
side check. If the head stops the rise, follow the landing branch
or record the airborne output of the foot probe. -/
def CornerStep (rom : ROM) (base k pickup : Nat) (x stop v next : Int)
    (out : LowerState) :=
  ∃ (raw w : Int) (h : Nat) (head : Byte),
    JumpMotion rom x raw v w ∧ base ≤ h + 5*(k+1) ∧ h < base ∧
    (k = 0 → NextAir rom base 0 h) ∧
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

set_option maxHeartbeats 800000 in
theorem CornerStep.advance (code : PairCode rom) (brick : LowerHeadCode rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (strip : StripCode rom)
    (corner : CornerCode rom) (row : base = 144 ∨ base = 160 ∨ base = 176)
    (prior : Retreat base k pickup origin x v) (time : k < 4)
    (start : origin ≤ 473*256) (left : 469*256 ≤ x)
    (step : CornerStep rom base k pickup x stop v next out) :
    Resumed out ∨ (out.vy.msb = true ∧ Retreat base (k+1) pickup origin stop next) := by
  obtain ⟨raw,w,h,head,motion,bottom,high,jump,hit,empty,rise,fall⟩ := step
  obtain ⟨slow,reset,bound,small⟩ := prior
  obtain ⟨pos,gain,lo,hi⟩ := motion.bounds code.movement left (by split at bound <;> omega) slow
  have edge : h < 128 → raw < 472*256 := by
    intro above
    obtain ⟨limit,back⟩ := small (by omega)
    have := back (by omega)
    omega
  cases sign : head.msb with
  | false =>
    have low : 128 ≤ h := by
      apply Nat.le_of_not_gt
      intro above
      have short := edge above
      have := cornerRise corner (by omega) (by omega) (by omega) above (empty above short)
      simp [sign] at this
    have cap : h ≤ 175 := by omega
    clear row bound
    obtain ⟨snap,keep⟩ := fall sign
    left
    by_cases land : h%16 < 5
    · obtain ⟨_,height,mode⟩ := (snap land).result code.snap
      by_cases top : out.y = 128
      · exact .inr ⟨top,mode⟩
      exact .inl (.inl ⟨mode,by omega⟩)
    obtain ⟨eq,air,vy⟩ := keep (by omega)
    exact .inl (.inr ⟨air,by omega,by omega,vy ▸ sign⟩)
  | true =>
    have first : k = 0 → raw < 472*256 := by
      intro zero
      apply Int.lt_of_not_ge
      intro far
      have height := (jump zero).height code.jump code.gravity (by omega)
      have := (hit zero far).stopped brick (by omega) (by omega) row height
      simp [sign] at this
    have cap : h ≤ 175 ∧ 124 ≤ h := by omega
    clear row
    obtain ⟨moving,coin|side⟩ := rise sign
    · obtain ⟨eq,coin,advance,retain⟩ := coin
      have := reset (by omega)
      right
      refine ⟨moving,by omega,by omega,?_,by omega⟩
      split at bound <;> split <;> omega
    obtain ⟨push,retreat,clear⟩ :=
      side.retreat code.wall loop column strip (by omega) (by omega) pos (by omega) lo hi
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

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.CornerStep.advance
