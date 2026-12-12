import Speedrun.Continue

namespace Speedrun.Warps.Retry
open Speedrun.Selector

/-- One-based world and level, with the halfway page for each level
in the direct route. -/
inductive Mark : Nat → Nat → Nat → Prop where
  | one : Mark 1 1 5
  | tunnel : Mark 1 2 6
  | four : Mark 4 1 6
  | roof : Mark 4 2 6
  | eight : Mark 8 1 0
  | bullet : Mark 8 2 0
  | hammer : Mark 8 3 0
  | castle : Mark 8 4 0

def select (rom : ROM) (w l : Nat) (camera : Byte) (s : CPU) (test : Byte → Bool) :=
  run rom (.call 0x9212 0x9282) (fun m => test (m 0x75b)) 24 0x91e9
    (((s.store 0x75f (BitVec.ofNat 8 (w-1))).store 0x75c
      (BitVec.ofNat 8 (l-1))).store 0x71a camera)

def Code (rom : ROM) :=
  ∀ {w l p}, Mark w l p → ∀ camera s test, select rom w l camera s test =
    test (if p ≤ camera.toNat then BitVec.ofNat 8 p else 0)

open World11 DrawClock

/-- A failed attempt pays for a fall from below the playfield to
the life-loss threshold and the seven-count lives timer. Omit
all other restart work, including music and checkpoint loading. -/
def Delay (frames : Nat) :=
  ∃ fall phase wait, Travel (5*256) (4*256 - (2*256+5)) fall ∧
    Intro.Expiry phase wait ∧ fall + wait ≤ frames

theorem delay_bound (h : Delay frames) : 229 ≤ frames := by
  obtain ⟨fall,p,n,motion,expiry,time⟩ := h
  have := travel_bound motion
  have := Intro.expires.mp expiry
  omega

/-- Effective horizontal distance excludes free pipe jumps. On a
loss, charge only progress to the camera page. The retained player
may resume after arbitrary intervening play. -/
inductive Attempts (rom : ROM) (w l : Nat) :
    Nat → Nat → Nat → Nat → Nat → Prop where
  | done (move : Travel 640 (goal-start) n) : Attempts rom w l start goal n 0 0
  | loss (s : CPU) (camera page : Byte)
      (code : ∀ test, select rom w l camera s test = test page)
      (move : Travel 640 (256*camera.toNat-start) t)
      (delay : Delay d)
      (rest : Attempts rom w l (256*page.toNat+40) goal n wait k) :
      Attempts rom w l start goal (t+n) (d+wait) (k+1)

theorem progress (safe : Code rom) (mark : Mark w l p)
    (h : Attempts rom w l start goal n wait k) :
    229*k ≤ wait ∧
    256*goal ≤ 256*(max start 40) + 640*n + (if p = 0 then 0 else 10240*k) := by
  induction h with
  | done move =>
    have := travel_bound move
    split <;> omega
  | loss s camera page code move delay rest ih =>
    have chosen := code (fun b => b == page)
    rw [safe mark, beq_self_eq_true] at chosen
    have eq := eq_of_beq chosen
    have dist := travel_bound move
    have := delay_bound delay
    have small : p < 256 := by cases mark <;> decide
    have sel : (if p ≤ camera.toNat then p else 0) = page.toNat := by
      split <;> rename_i cond <;> simp only [cond, ↓reduceIte] at eq <;>
        rw [← eq] <;> simp [Nat.mod_eq_of_lt small]
    split at sel <;> by_cases zero : p = 0 <;> simp only [zero, ↓reduceIte] at * <;> omega

end Speedrun.Warps.Retry
