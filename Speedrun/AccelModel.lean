import Speedrun.Accel
import Speedrun.OpeningJump

namespace Speedrun.World11.Accel

open NES

structure Frame where
  x : Int
  velocity : Velocity
  face : Nat
  moving : Nat
  running : Nat
  timer : Nat
  air : Bool

def initial : Frame := ⟨10240,⟨0,0⟩,1,0,0,0,false⟩

/-- Saved pad after filtering, grounded on entry, and which movement
routine runs this tick. The landing tick still uses air movement. -/
structure Input where
  pad : Nat
  grounded : Bool
  air : Bool

def Input.mask (i : Input) : Fin 4 :=
  if i.grounded ∧ i.pad / 4 % 2 = 1 then 0 else ⟨i.pad % 4, by omega⟩

namespace Frame

variable (s : Frame) (i : Input)

def project : State :=
  ⟨s.x,s.velocity.units,s.face,s.moving,s.running != 0,s.air⟩

def magnitude := (s.velocity.units / 256).natAbs

def refresh := !i.air && i.mask.val == s.moving && i.pad / 64 % 2 == 1

def mode : Pace :=
  if i.air then
    if 25 ≤ s.magnitude then .run else .walk
  else if i.mask.val = s.moving ∧ (i.pad / 64 % 2 = 1 ∨ 0 < s.timer - 1)
    then .run else .walk

def fast := s.running != 0 || 33 ≤ s.magnitude
def turn := s.face != s.moving

def skid := !i.air && i.pad % 128 != 0 && i.pad % 4 != s.moving && s.magnitude < 11

def base : Velocity := if s.skid i then ⟨0,0⟩ else s.velocity

def nextVelocity :=
  if i.air ∧ i.mask.val = 0 then s.base i
  else (s.base i).friction (physics false (s.mode i) s.fast false s.turn) i.mask

def nextRunning :=
  if i.air then s.running
  else if 28 ≤ s.magnitude then s.magnitude
  else if i.pad % 128 ≠ 0 ∧ i.pad % 4 = s.moving then 0 else s.running

def next : Frame :=
  let w := s.nextVelocity i
  ⟨s.x + 16 * (w.units / 256), w,
   if i.air ∨ i.mask.val = 0 then s.face else i.mask.val,
   if 256 ≤ w.units then 1 else if w.units < 0 then 2 else
     if s.skid i then s.face else s.moving,
   s.nextRunning i, if s.refresh i then 10 else s.timer - 1, i.air⟩

def Ready : Prop := s.velocity.bounded false ∧ (256 ≤ s.velocity.units → s.moving = 1)

theorem base_bounded (h : s.Ready) : (s.base i).bounded false := by
  unfold base
  split
  · simp [Velocity.bounded,speedLimit,signedByte]
  · exact h.1

theorem ready_next (h : s.Ready) : (s.next i).Ready := by
  refine ⟨?_, by simp only [next]; intro hv; simp [hv]⟩
  change (s.nextVelocity i).bounded false
  unfold nextVelocity
  split
  · exact s.base_bounded i h
  · exact Velocity.friction_bounded _ _ _ _ _ _ _ (s.base_bounded i h)

theorem rule (k : Nat) (h : s.Ready)
    (jump : k < 22 → s.air = true → s.face ≠ 1 → i.air = true) :
    Rule k s.project (s.next i).project i.mask (s.base i).units
      (physics false (s.mode i) s.fast false s.turn).adder (s.mode i) := by
  have pace : s.mode i = .run ∨ s.mode i = .walk := by
    unfold mode
    split <;> split <;> simp
  have threshold (n : Nat) : n ≤ s.magnitude ↔ s.velocity.units < -256*((n:Int)-1) ∨ 256*(n:Int) ≤ s.velocity.units := by
    unfold magnitude
    omega
  have slow : s.magnitude < 11 ↔ -2560 ≤ s.velocity.units ∧ s.velocity.units < 2816 := by
    unfold magnitude
    omega
  refine ⟨h.2,jump,rfl,?_,?_,pace,?_,?_,?_,?_,?_⟩
  · simp only [base, project]
    split
    · rename_i eq
      simp [skid,slow] at eq
      exact .inr ⟨rfl,by omega,by omega⟩
    · exact .inl rfl
  · simp only [next,project]
    intro ground nz ne lo hi
    have raw : i.mask.val = i.pad % 4 := by
      unfold Input.mask at nz ⊢
      split <;> first | rfl | simp_all
    have yes : s.skid i = true := by
      simp [skid,ground,slow]
      omega
    simp only [base,yes,↓reduceIte]
    rfl
  · simp only [next,project,mode,threshold]
    intro run
    split at run <;> split at run <;> simp_all <;> omega
  · simp [next,project,nextRunning,threshold]
    intro hot
    repeat' split at hot
    all_goals omega
  · have high : 33 ≤ s.magnitude ↔ s.velocity.units < -8192 ∨ 8448 ≤ s.velocity.units := by
      unfold magnitude
      omega
    simp [physics,fast,turn,project,high]
    repeat' split
    all_goals simp_all
  · simp only [next,project,nextVelocity]
    split
    · rename_i eq
      exact .inr ⟨eq.1,eq.2,rfl⟩
    · exact .inl (friction_change _ _ _ _ _ (by rcases pace with e|e <;> simp [e])
        (s.base_bounded i h))
  · simp only [next,project]
    omega

end Frame
end Speedrun.World11.Accel
