import Speedrun.PadTrace

namespace Speedrun.Warps.Skid.PadMotion
open Selector NES World11.Accel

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
end Speedrun.Warps.Skid.PadMotion
