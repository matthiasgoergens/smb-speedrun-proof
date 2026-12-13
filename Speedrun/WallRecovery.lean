import Speedrun.PadTrace

namespace Speedrun.Warps.Skid.PadMotion
open Selector NES World11.Accel

/-- No field link across the handler itself is needed for facing,
saved magnitude or the fractional velocity byte. -/
theorem handlerKeeps (wall : ImpedeBlock rom) (s : CPU)
    (test : Byte → Byte → Byte → Bool) :
    check rom (fun m ↦ test (m 0x33) (m 0x700) (m 0x705)) 36 0xdf4b s =
      test (s.ram 0x33) (s.ram 0x700) (s.ram 0x705) := by
  rw [wall]
  simp only [choose]
  repeat' split
  all_goals rfl

/-- After the last push from the left, either skip the handler or
observe its exit. A new timer of 16 on the left needs a new release. -/
def Contact (rom : ROM) (p z y w : Int) :=
  (p = y ∧ z = w) ∨ ∃ t : CPU, coord t.ram = p ∧ (velocity t.ram).units = z ∧
    check rom (fun m ↦ decide (coord m = y ∧ (velocity m).units = w ∧
      (t.ram 0 = 1 ∨ m 0x785 ≠ 16))) 36 0xdf4b t = true

theorem Contact.result (wall : ImpedeBlock rom) (contact : Contact rom p z y w)
    (room : y < 16777216-256) :
    (p = y ∧ z = w) ∨ (y = p-256 ∧ w = z%256) := by
  rcases contact with keep | ⟨t,rfl,rfl,seen⟩
  · exact .inl keep
  by_cases side : t.ram 0 = 1
  · have reduced : check rom (fun m ↦ decide (coord m = y ∧ (velocity m).units = w))
        36 0xdf4b t = true := by simpa only [side,true_or,and_true] using seen
    have eq := right_wall wall t (fun a b _ ↦ decide (a = y ∧ b = w))
    rw [sameStore t 0 1 side] at eq
    rw [eq] at reduced
    dsimp only at reduced
    split at reduced
    · exact .inl (of_decide_eq_true reduced)
    obtain ⟨atY,atW⟩ := of_decide_eq_true reduced
    have bound : 0 ≤ coord t.ram ∧ coord t.ram < 16777216 := by
      simp only [coord,position,PlayerX.position,HorizontalPosition.units,BitVec.val_toFin]
      omega
    exact .inr ⟨by omega,atW.symm⟩
  have branch : inv (equal (t.ram 0 - 1) 0) = true := by
    generalize t.ram 0 = b at side ⊢
    revert b
    decide +kernel
  rw [wall] at seen
  simp only [choose,branch,↓reduceIte] at seen
  split at seen
  · have h := of_decide_eq_true seen
    exact .inl ⟨h.1,h.2.1⟩
  exact (False.elim (((of_decide_eq_true seen).2.2.resolve_left side) rfl))


/-- A speed for the displacement inequality only. If a reset still
advances, round its net displacement up to a speed byte and leave
room for the largest possible next acceleration from rest. -/
def credit (x y w : Int) :=
  if x < y ∧ w ≤ 255 then max 711 (256*((y-x+15)/16)) else w

theorem covers (x y w : Int) :
    w = credit x y w ∨ (w ≤ 255 ∧ 711 ≤ credit x y w) := by
  unfold credit
  split <;> omega

def Linked (rom : ROM) (x y v w : Int) (face next : Nat) (old saved : Byte) :=
  (∃ p z, Update rom x p v z face next old saved ∧ Contact rom p z y w) ∨
    (y ≤ x ∧ w = v ∧ saved = old)

/-- A right correction that leaves positive progress requires at
least 17 speed units in the high byte and removes 16 of them. -/
private theorem corrected (h : p-x ≤ max 0 (16*(z/256)))
    (hit : y = p-256) (reset : w = z%256) :
    y-x ≤ max 0 (16*(credit x y w/256)) ∧
    (credit x y w = w ∨
      (4352 ≤ z ∧ credit x y w ≤ max 711 (z-4096))) := by
  unfold credit
  split <;> omega

private theorem transfer (step : Recovery.Step v z face next)
    (inbound : v = u ∨ (v ≤ 255 ∧ 711 ≤ u))
    (outbound : q ≤ z ∨ q ≤ 255) : Recovery.Step u q face next := by
  have := step.gain
  have := step.right
  have := step.turn
  constructor <;> intros <;> omega

theorem Linked.bounds (code : Code rom) (pair : PairCode rom)
    (link : Linked rom x y v w face next old saved)
    (left : 128*256 ≤ x) (room : y < 16777216-256)
    (input : Consistent v old) (inbound : v = u ∨ (v ≤ 255 ∧ 711 ≤ u)) :
    Consistent w saved ∧ Recovery.Step u (credit x y w) face next ∧
    y-x ≤ max 0 (16*(credit x y w/256)) ∧
    (credit x y w ≠ w → 4352 ≤ max u 0 + 456 ∧
      credit x y w ≤ max 711 (max u 0 + 456 - 4096)) := by
  rcases link with ⟨p,z,call,contact⟩ | ⟨back,rfl,rfl⟩
  · obtain ⟨post,gain,move,_⟩ := call.travel code pair.movement (by omega) input
    have step : Recovery.Step v z face next := by
      by_cases pos : 256 ≤ v
      · have obs := call.observed pair.movement pair.direction left input pos
        obtain ⟨_,actual⟩ := obs.call code (i := 1) (by decide)
        exact (actual.bounds pair.movement).1
      exact ⟨gain,by omega,by omega⟩
    rcases contact.result pair.wall room with ⟨rfl,rfl⟩ | ⟨hit,reset⟩
    · have eq : credit x p z = z := by unfold credit; split <;> omega
      rw [eq]
      exact ⟨post,transfer step inbound (.inl (by omega)),move,by omega⟩
    obtain ⟨dist,limit⟩ := corrected move hit reset
    exact ⟨⟨by omega,by omega⟩,transfer step inbound (by omega),dist,by omega⟩
  have eq : credit x y w = w := by unfold credit; split <;> omega
  rw [eq]
  exact ⟨input,⟨by omega,by omega,by omega⟩,by omega,by omega⟩

#print axioms Linked.bounds

/-- The index is the number of completed moves. -/
def credited (x : Nat → Int) (b : Nat) (v : Nat → Int) : Nat → Int
  | 0 => v 0
  | j+1 => credit (x (b+j)) (x (b+j+1)) (v (j+1))

theorem credited.coversAt (x : Nat → Int) (b : Nat) (v : Nat → Int) (j : Nat) :
    v j = credited x b v j ∨ (v j ≤ 255 ∧ 711 ≤ credited x b v j) := by
  cases j
  · exact .inl rfl
  exact covers _ _ _

structure Walls (rom : ROM) (x : Nat → Int) (b n : Nat) (v : Nat → Int)
    (f : Nat → Nat) (cache : Nat → Byte) : Prop where
  initial : Chain rom x b 0 v f cache
  left : ∀ j < n, 128*256 ≤ x (b+j)
  room : ∀ j < n, x (b+j+1) < 16777216-256
  calls : ∀ j < n, Linked rom (x (b+j)) (x (b+j+1)) (v j) (v (j+1))
    (f j) (f (j+1)) (cache j) (cache (j+1))

namespace Walls
variable (code : Code rom) (pair : PairCode rom) (c : Walls rom x b n v f cache)

include code pair c in
theorem consistent (hi : j ≤ n) : Consistent (v j) (cache j) := by
  induction j with
  | zero => exact c.initial.consistent code pair (by decide)
  | succ i ih =>
    exact ((c.calls i hi).bounds code pair (c.left i hi) (c.room i hi)
      (ih (by omega)) (credited.coversAt x b v i)).1

include code pair c in
theorem trace (len : k ≤ n) : Recovery.Trace x b k (credited x b v) f := by
  have data (j : Nat) (hi : j < k) :=
    (c.calls j (by omega)).bounds code pair (c.left j (by omega)) (c.room j (by omega))
      (c.consistent code pair (by omega)) (credited.coversAt x b v j)
  exact ⟨(c.initial.start pair.wall).2,fun j hi ↦ (data j hi).2.1,
    fun j hi ↦ (data j hi).2.2.1⟩

include code pair c in
/-- Up to move 19 a correction with positive progress cannot have
a displacement bound as high as the cheapest recovery needs. -/
theorem genuine (len : 21 ≤ n) (hi : j < 20) :
    credited x b v j = v j ∨ (9 < j ∧ credited x b v j < 5344) := by
  cases j with
  | zero => exact .inl rfl
  | succ i =>
    have r := c.trace code pair len
    have h := ((c.calls i (by omega)).bounds code pair (c.left i (by omega)) (c.room i (by omega))
      (c.consistent code pair (by omega)) (credited.coversAt x b v i)).2.2.2
    have upper : credited x b v i ≤ 335 + 416*min 15 (i:Int) + 456*max 0 ((i:Int)-15) := by
      cases i with
      | zero => have := r.start; omega
      | succ t =>
        have := r.speed (i := t) (by omega)
        unfold Recovery.limit at this
        omega
    generalize e : credit (x (b+i)) (x (b+i+1)) (v (i+1)) = q at h
    change credited x b v (i+1) = q at e
    rw [e]
    omega

end Walls

#print axioms Walls.genuine

namespace Walls
variable (code : Code rom) (pair : PairCode rom) (c : Walls rom x b n v f cache)
include code pair c

theorem realBand (len : 21 ≤ n)
    (band : ∀ j, 14 ≤ j → j < 20 → threshold j ≤ credited x b v j)
    (lo : 14 ≤ j) (hi : j < 20) : 5344 ≤ v j ∧ credited x b v j = v j := by
  have minSpeed : 5344 ≤ threshold j := by unfold threshold; split <;> decide
  have := band j lo hi
  have := c.genuine code pair len hi
  omega

theorem samples (len : 21 ≤ n)
    (band : ∀ j, 14 ≤ j → j < 20 → threshold j ≤ credited x b v j)
    (endpt : k ≤ 19) : Samples rom x b (credited x b v) f k := by
  intro j hi take _ gain
  have lo : 14 ≤ j := by unfold crossingIndex at take; split at take <;> omega
  obtain ⟨positive,eq⟩ := c.realBand code pair len band lo (by omega)
  obtain ⟨fast,next⟩ := c.realBand code pair len band (j := j+1) (by omega) (by omega)
  rw [eq,next]
  rcases c.calls j (by omega) with ⟨p,z,call,contact⟩ | stopped
  · rcases contact.result pair.wall (c.room j (by omega)) with ⟨rfl,rfl⟩ | reset
    · exact call.observed pair.movement pair.direction (c.left j (by omega))
        (c.consistent code pair (by omega)) (by omega)
    omega
  omega

theorem firstWall (len : 21 ≤ n) (obs : WallInputs rom x endpt a b n v) :
    WorldStore.FirstWall rom x endpt a b := by
  refine ⟨obs.left,obs.right,obs.approach,?_,obs.last⟩
  by_cases early : b ≤ 212
  · rw [WorldStore.ReleaseCheck,ite_eq_left early]
    intro lo hi
    have eq : credited x b v 2 = v 2 := by
      have := c.genuine code pair len (j := 2) (by decide)
      omega
    exact ⟨_,_,c.trace code pair len,by rw [eq]; exact obs.second early lo hi⟩
  by_cases late : b = 213
  · subst b
    change PipeScroll.LateRecovery rom x a 213 endpt
    apply PipeScroll.PadRecovery.project code
    intro final _
    refine ⟨fun near ↦ obs.entry final (.inl ⟨rfl,near⟩),_,_,c.trace code pair len,
      fun _ band _ ↦ ?_⟩
    exact ⟨c.samples code pair len band (by unfold PipeScroll.probes; split <;> omega),
      fun small ↦ c.trace code pair (obs.extra rfl final small)⟩
  simp only [WorldStore.ReleaseCheck,ite_eq_right early,ite_eq_right late]
  exact fun tick impact final near ↦ obs.entry final (.inr ⟨tick,impact,near⟩)

end Walls
#print axioms Walls.firstWall

namespace Walls
open Offsets
variable (code : Code rom) (pair : PairCode rom) (c : Walls rom x b n v f cache)
include code pair c

/-- Restart the bound with actual RAM velocity, even when a correction
on the preceding move needed a larger value for its displacement. -/
theorem restart (slow : v j ≤ 255) (len : j+k ≤ n) :
    Recovery.Trace x (b+j) k (fun i ↦ if i = 0 then v j else credited x b v (j+i))
      (fun i ↦ f (j+i)) := by
  have r := c.trace code pair (Nat.le_refl _)
  refine ⟨slow,?_,?_⟩
  · intro i hi
    cases i with
    | zero =>
      have h := (c.calls j (by omega)).bounds code pair (c.left j (by omega)) (c.room j (by omega))
        (c.consistent code pair (by omega)) (u := v j) (.inl rfl)
      exact h.2.1
    | succ i => exact r.step (j+i.succ) (by omega)
  intro i hi
  rw [Nat.add_assoc b j i]
  exact r.move (j+i) (by omega)

theorem resetCost (len : 21 ≤ n) (lo : 1 ≤ j) (hi : j ≤ 20) (slow : v j ≤ 255) :
    lost x b + 7648 ≤ lost x (b+21) := by
  have prices : ∀ i : Fin 21, 1 ≤ i.val →
      7648 ≤ deficit Recovery.limit i.val + deficit Recovery.limit (21-i.val) := by decide +kernel
  have price := prices ⟨j,by omega⟩ lo
  change 7648 ≤ deficit Recovery.limit j + deficit Recovery.limit (21-j) at price
  have pre := charge (recovery_window (c.trace code pair len) (k := j) (by omega) (by omega))
  have post := charge (recovery_window (c.restart code pair slow (k := 21-j) (by omega))
    (Nat.le_refl _) (by omega))
  rw [show b+j+(21-j)=b+21 by omega] at post
  omega

theorem uninterrupted (len : 21 ≤ n) (cheap : lost x (b+21) < lost x b + 7648) :
    Recovery.Trace x b 20 v f ∧ ∀ j, 1 ≤ j → j ≤ 20 → 256 ≤ v j := by
  have pos (j : Nat) (lo : 1 ≤ j) (hi : j ≤ 20) : 256 ≤ v j := by
    apply Int.le_of_not_gt
    intro slow
    have := c.resetCost code pair len lo hi (by omega)
    omega
  have same (j : Nat) (hi : j ≤ 20) : credited x b v j = v j := by
    cases j with
    | zero => rfl
    | succ i =>
      have := credited.coversAt x b v (i+1)
      have := pos (i+1) (by omega) hi
      omega
  have r := c.trace code pair len
  refine ⟨⟨r.start,?_,?_⟩,pos⟩
  · intro i hi
    rw [← same i (by omega),← same (i+1) hi]
    exact r.step i (by omega)
  intro i hi
  rw [← same (i+1) hi]
  exact r.move i (by omega)

end Walls
#print axioms Walls.uninterrupted

open WorldStore FreezeSearch

/-- Insert a recorded first-wall impact into the series consumed by
FirstWallRoom without requiring a separate recovery trace. -/
theorem Walls.record (code : Code rom) (pair : PairCode rom)
    (c : Walls rom x b k v f cache) (len : 21 ≤ k)
    (prev : SeriesWith x (fun i j ↦ MotionPrefix x i j ∧
      FirstWallCheck rom x s n eventCount i j) a u count)
    (hit : x (a+1) - x a ≤ 384) (motion : MotionPrefix x a b) (duration : a+2 ≤ b)
    (camera : w ≤ u - 1 + x (b+15)/256 - x (a+1)/256)
    (obs : n ≤ 576 → eventCount = 1 → 50 ≤ a → b+21 ≤ n-6 →
      x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 →
      FourTwo.Contender x a b → PipeBudget x a b n → WallInputs rom x n a b k v) :
    SeriesWith x (fun i j ↦ MotionPrefix x i j ∧
      FirstWallCheck rom x s n eventCount i j) (b+21) w (count+1) :=
  .bump prev hit ⟨motion,fun short one start stop reach contender budget ↦
    .inl (c.firstWall code pair len (obs short one start stop reach contender budget))⟩
    duration camera (c.trace code pair len)

#print axioms Walls.record
end Speedrun.Warps.Skid.PadMotion
