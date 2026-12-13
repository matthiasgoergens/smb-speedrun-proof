import Speedrun.InterruptedRooms

namespace Speedrun.Warps.Skid
open Selector Offsets NES

/-- Observe motion before a forward correction. The incoming velocity
is linked across animation (in particular, no skid reset). Only the
sign of the resulting speed byte, before the correction, is needed. -/
def PushEntry (rom : ROM) (v : Int) :=
  ∃ (s : CPU) (reg : Byte) (buttons : Fin 4) (air : Bool),
    (velocity s.ram).units = v ∧ (velocity s.ram).bounded false ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    (∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t) ∧
    motion rom air s reg (fun m _ => decide ((velocity m).units ≤ 255)) = true

theorem PushEntry.slow (movement : MotionCode rom) (entry : PushEntry rom v) : v ≤ 711 := by
  obtain ⟨s,reg,buttons,air,rfl,bounded,mask,⟨p,h,t,land,table⟩,seen⟩ := entry
  have cap := (nextSpeed_bounded air s buttons bounded ⟨p,h,false,t,table⟩).1
  rw [motion_result movement air s reg buttons mask cap
    (fun _ u => decide (u.units ≤ 255)),decide_eq_true_eq] at seen
  unfold nextSpeed at seen
  split at seen
  · omega
  rw [table] at seen
  have limits : let m := physics false p h false t;
                -48 ≤ signedByte m.left ∧ signedByte m.left < 0 ∧
                0 < signedByte m.right ∧ signedByte m.right ≤ 48 ∧ m.adder ≤ 456 := by
    cases p <;> cases h <;> cases t <;> first | contradiction | decide
  simp only [Velocity.bounded,speedLimit,Bool.false_eq_true,↓reduceIte] at bounded
  obtain ⟨_,_,_,_,_⟩ := limits
  have slow (add : Bool)
      (test : ((velocity s.ram).adjust (physics false p h false t) add).units ≤ 255) :
      (velocity s.ram).units ≤ 711 := by
    have eq := ((velocity s.ram).adjust_exact (physics false p h false t) add
      (by omega) (by omega) (by omega) (by omega)).1
    unfold Velocity.units at test
    cases add <;> simp only [Bool.false_eq_true,↓reduceIte] at eq <;> omega
  unfold Velocity.friction at seen
  split at seen
  · split at seen
    · omega
    exact slow _ seen
  exact slow _ seen

/-- A forward change at the wall routine certifies the speed observation.
The lower margin excludes a backwards correction wrapping through zero. -/
theorem PushEntry.ofWall (wall : ImpedeBlock rom)
    (s u : CPU) (reg : Byte) (buttons : Fin 4) (air : Bool)
    (bounded : (velocity s.ram).bounded false)
    (mask : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (table : ∃ p h t, p ≠ Pace.swim ∧ limits s.ram = physics false p h false t)
    (link : ∀ test : Int → Bool,
      motion rom air s reg (fun m _ => test (velocity m).units) = test (velocity u.ram).units)
    (margin : 256 ≤ coord u.ram)
    (range : -40 ≤ signedByte (velocity u.ram).speed)
    (push : check rom (fun m => decide (coord u.ram < coord m)) 36 0xdf4b u = true) :
    PushEntry rom (velocity s.ram).units := by
  refine ⟨s,reg,buttons,air,rfl,bounded,mask,table,?_⟩
  rw [link (fun z => decide (z ≤ 255)),decide_eq_true_eq]
  rw [impede_position wall u range (fun z => decide (coord u.ram < z)),decide_eq_true_eq] at push
  have slow : signedByte (velocity u.ram).speed ≤ 0 := by
    unfold collisionCorrection at push
    split at push <;> split at push <;> omega
  unfold Velocity.units
  omega

/-- q ordinary moves before the first push. Only the last ordinary
move needs the connection to the first push. -/
def RunUp (rom : ROM) (x : Nat → Int) (a q : Nat) :=
  ∃ v : Nat → Int, v 0 ≤ 255 ∧ PushEntry rom (v q) ∧
    ∀ i < q, ∃ face next air,
      Call rom (i+1) (x (a+1+i)) (x (a+1+i+1)) (v i) (v (i+1)) face next air

private def reach : Nat → Int
  | 0 => 0
  | i+1 => reach i + 16*((255+456*((i : Int)+1))/256)

private theorem RunUp.cost (motion : MotionCode rom) (path : RunUp rom x a q)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1)-x i ≤ 256)
    (endpt : a+1+q ≤ b) (before : j < q) :
    256*((j : Int)+1) - reach j - 32 ≤ slip x a b := by
  obtain ⟨v,start,entry,steps⟩ := path
  have prefixBound (k : Nat) (time : k ≤ q) :
      x (a+1+k) ≤ x (a+1) + reach k ∧ v k ≤ 255+456*(k : Int) := by
    induction k with
    | zero => simp [reach,start]
    | succ k ih =>
      obtain ⟨_,_,_,call⟩ := steps k time
      obtain ⟨step,move,_⟩ := call.bounds motion
      have := step.gain
      have := ih (by omega)
      rw [← Nat.add_assoc,reach]
      omega
  have tail (u t : Nat) (lo : a+1 ≤ u) (le : u ≤ t) (hi : t ≤ b) :
      x t ≤ x u + 256*((t : Int)-u) := by
    induction le with
    | refl => omega
    | @step t le ih =>
      change u ≤ t at le
      have := ih (by omega)
      have := cap t (by omega) hi
      rw [Nat.succ_eq_add_one]
      omega
  obtain ⟨_,_,_,call⟩ := steps (q-1) (by omega)
  have last := (call.bounds motion).2.1
  rw [Nat.add_assoc (a+1) (q-1),Nat.sub_add_cancel (by omega : 1 ≤ q)] at last
  have := entry.slow motion
  have := (prefixBound j (by omega)).1
  have := tail (a+1+j) (a+1+(q-1)) (by omega) (by omega) (by omega)
  have := tail (a+1+q) b (by omega) endpt (by omega)
  unfold slip
  omega

/-- Even granting a full pixel on every update from the first
correction, seven such updates do not suffice to reach X = 477. -/
theorem RunUp.short (motion : MotionCode rom) (path : RunUp rom x a q)
    (cap : ∀ i, a+1 ≤ i → i < b → x (i+1)-x i ≤ 256)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (right : x (a+1) < 469*256) (deadline : lost x b ≤ 14112)
    (endpt : a+1+q ≤ b) (span : b ≤ a+1+q+7) : x b < 477*256 := by
  have start := candidate.2.2.1 s opening
  obtain ⟨hit,gain,len,_⟩ := candidate.1
  unfold lost at start deadline
  have k : b ≤ a+1+14 := by omega
  have range (j : Nat) (time : j < q) :
      256*((j : Int)+1) - reach j - 32 ≤ 256*((b : Int)-a-1) - (x b - x (a+1)) :=
    path.cost motion cap endpt time
  by_cases late : a ≥ 200 ∧ a+1+12 ≤ b
  · have := range 4 (by omega)
    rw [show reach 4 = 320 by decide] at this
    omega
  have all : ∀ j : Fin 7, reach j.val ≤ 640 ∧ (j.val ≤ 3 → reach j.val ≤ 192) := by decide
  let j := min (q-1) (b-(a+1+8))
  have small : j ≤ 6 := by unfold j; omega
  have h := range j (by unfold j; omega)
  have r : reach j ≤ 640 ∧ (j ≤ 3 → reach j ≤ 192) := all ⟨j,by omega⟩
  unfold j at *
  omega

#print axioms PushEntry.slow
#print axioms RunUp.short

end Speedrun.Warps.Skid
