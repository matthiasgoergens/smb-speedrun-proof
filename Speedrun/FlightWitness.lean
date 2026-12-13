import Speedrun.FlightSpeed

namespace Speedrun.Warps.Skid.Witness
open Selector NES World11.Accel Offsets

private def speed (i : Nat) : Nat :=
  if i = 0 then 255 else if i ≤ 5 then 295 + 416*i
  else if i = 6 then 2831 else 3039 + 416*(min i 16-7) + 456*(i-16)

private def v (i : Nat) : Int := speed i
private def face (i : Nat) := if i = 6 then 1 else 3
private def air (i : Nat) := decide (i < 5 ∨ 7 ≤ i)

private def post : Nat → Nat
  | 0 => 122096
  | i+1 => post i + 16*(speed (i+1)/256)

private def pos (i : Nat) : Int :=
  if i ≤ 50 then (Drop.play i).x
  else if i ≤ 200 then 640*(i : Int) - 8336
  else if i < 213 then 120048 + 256*min ((i : Int)-201) 8
  else post (i-213)

private def frame (i : Nat) : Frame :=
  ⟨pos (213+i),⟨⟨speed i / 256 % 256,by omega⟩,⟨speed i % 256,by omega⟩⟩,
    face i,if i = 0 then 2 else 1,1,0,air i⟩

private def pad (i : Nat) : Input :=
  ⟨if i = 5 then 65 else if i = 6 then 3 else 1,!air i,air i⟩

private def pace (i : Nat) := if i = 0 ∨ i = 5 then Pace.run else Pace.walk

private def cpu (i : Nat) : CPU :=
  let p := physics false (pace i) true false (decide (i ≠ 6))
  let x := post i
  let m : RAM := fun a ↦ match a with
    | 0x57 => BitVec.ofNat 8 (speed i / 256)
    | 0x705 => BitVec.ofNat 8 (speed i)
    | 0x33 => BitVec.ofNat 8 (face i)
    | 12 => BitVec.ofNat 8 (pad i).mask.val
    | 0x490 => 3
    | 0x6d => BitVec.ofNat 8 (x / 65536)
    | 0x86 => BitVec.ofNat 8 (x / 256)
    | 0x400 => BitVec.ofNat 8 x
    | 0x450 => ⟨p.left⟩
    | 0x456 => ⟨p.right⟩
    | 0x701 => BitVec.ofNat 8 (p.adder / 256)
    | 0x702 => BitVec.ofNat 8 p.adder
    | _ => 0
  ⟨m,0,0,false,false,false⟩

set_option maxHeartbeats 3000000 in
private theorem calls (code : MotionCode rom) : Calls rom pos 213 v face air 8 := by
  intro i hi
  refine ⟨cpu i,0,frame i,pad i,(pad i).mask,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ⟨pace i,true,decide (i ≠ 6),?_,?_⟩,?_,?_,?obs⟩
  case obs =>
    have filt : ((cpu i).ram 12 &&& (cpu i).ram 0x490).toNat = (pad i).mask.val := by
      exact (by decide +kernel : ∀ j : Fin 8, ((cpu j.val).ram 12 &&& (cpu j.val).ram 0x490).toNat =
        (pad j.val).mask.val) ⟨i,hi⟩
    have cap : ((cpu i).ram 0x456).toNat < 128 :=
      (by decide +kernel : ∀ j : Fin 8, ((cpu j.val).ram 0x456).toNat < 128) ⟨i,hi⟩
    unfold coord
    rw [motion_facing code _ _ _ _ filt cap (fun q u d ↦ decide
      (d.toNat = face (i+1) ∧
       ((q.position.units = pos (213+i+1) ∧ u.units = v (i+1)) ∨
        (pos (213+i+1) ≤ pos (213+i) ∧ v (i+1) ≤ 255))))]
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel
  all_goals
    have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals first
      | rfl
      | decide +kernel
      | (unfold Frame.Ready Velocity.bounded; decide +kernel)
      | (intro h; first | rfl | exact False.elim ((by decide : ¬256 ≤ v 0) h))

private theorem trace : Recovery.Trace pos 213 21 v face := by
  refine ⟨by decide,?_,?_⟩
  · intro i hi
    constructor
    · exact (by decide +kernel : ∀ j : Fin 21, v (j.val+1) ≤ max (v j.val) 0 + 456) ⟨i,hi⟩
    · exact (by decide +kernel : ∀ j : Fin 21, 256 ≤ v j.val → v j.val < 6400 →
        face j.val = 1 → v (j.val+1) ≤ v j.val + 228) ⟨i,hi⟩
    · exact (by decide +kernel : ∀ j : Fin 21, 256 ≤ v j.val → v j.val < 6400 →
        face (j.val+1) ≠ 1 → v (j.val+1) ≤ v j.val + 416) ⟨i,hi⟩
  · intro i hi
    exact (by decide +kernel : ∀ j : Fin 21, pos (213+j.val+1) - pos (213+j.val) ≤
      max 0 (16*(v (j.val+1)/256))) ⟨i,hi⟩

/-- A local counterexample to demanding six airborne updates.
The eight calls are independently initialised. In particular the
running flag can be restored between calls and the first magnitude
can be stale. The approach after tick 50 uses only the displacement cap. -/
theorem groundSixth (code : MotionCode rom) :
    ∃ x u f fly, Drop.Opening x Drop.play ∧ FourTwo.Contender x 200 213 ∧ slip x 200 213 = 1024 ∧
      Urgent x 200 213 ∧ Recovery.Trace x 213 21 u f ∧ 0 ≤ u 0 ∧
      Calls rom x 213 u f fly 8 ∧ (∀ i < 5, fly i = true) ∧ fly 5 = false := by
  refine ⟨pos,v,face,air,?_,?_,by decide,.inl (by decide),trace,by decide,calls code,?_,by decide⟩
  · exact { Drop.witness with pos := fun i hi ↦ by simp only [pos,hi,↓reduceIte] }
  · refine ⟨⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide,
      by decide,v,face,trace,by decide⟩,by decide,fun _ _ ↦ by decide,?_⟩
    intro i hi
    by_cases early : i < 50
    · have step := Drop.witness.window i early
      simp only [Nat.zero_add] at step
      simp only [pos,show i+1 ≤ 50 by omega,show i ≤ 50 by omega,↓reduceIte]
      omega
    by_cases edge : i = 50
    · subst i
      change 24304 ≤ (Drop.play 50).x + 640
      rw [Drop.optimal.1]
      decide
    simp only [pos,show ¬ i+1 ≤ 50 by omega,show ¬ i ≤ 50 by omega,↓reduceIte]
    have last : i+1 = 213 → post (i+1-213) = 122096 := by
      intro eq
      rw [eq]
      rfl
    repeat' split
    all_goals omega
  · intro i hi
    simp [air,hi]

end Speedrun.Warps.Skid.Witness
#print axioms Speedrun.Warps.Skid.Witness.groundSixth
