import Speedrun.Drop34
import Speedrun.DropFrontier

namespace Speedrun.Warps.Drop
open World11.Accel Offsets

private theorem Opening.bound (o : Opening x s) (time : k ≤ 13) :
    ∃ z ∈ rows k, z.covers k (x 34) (s (34+k)).project := by
  induction k with
  | zero =>
    obtain ⟨_,v,face,cold⟩ := o.fall
    exact ⟨⟨5320,0,true⟩,by simp [rows],by
      simp [Node.covers,Frame.project,face,cold,o.pos 34 (by decide),v]⟩
  | succ k ih =>
    obtain ⟨n,mem,h⟩ := ih (by omega)
    obtain ⟨pad,ready,eq,_⟩ := o.steps (34+k) (by omega)
    have rule := (s (34+k)).rule pad 22 ready (by omega)
    rw [eq] at rule
    rw [← Nat.add_assoc]
    exact Drop.advance rule mem time h

theorem Opening.cost (o : Opening x s) : lost x 0 + 18416 ≤ lost x 50 := by
  have a := charge o.fall.1
  rw [show deficit drop 34 = 16048 by decide +kernel,Nat.zero_add] at a
  obtain ⟨z,mem,h⟩ := o.bound (k := 13) (by decide)
  have gain : z.gain ≤ 5952 := by
    simp [rows] at mem
    rcases mem with rfl|rfl <;> decide
  have b : (s 47).x ≤ x 34 + z.gain := h.2.1
  rw [o.pos 47 (by decide)] at b
  have tail (i : Nat) (hi : i < 50) : x (i+1) ≤ x i + 640 := by
    obtain ⟨pad,ready,eq,_⟩ := o.steps i hi
    have speed := ((s i).ready_next pad ready).1
    rw [eq] at speed
    have rule := (s i).rule pad 22 ready (by omega)
    rw [eq] at rule
    have dx := rule.position
    simp only [Frame.project,o.pos (i+1) hi,o.pos i (by omega),NES.Velocity.units] at dx
    simp [NES.Velocity.bounded,NES.speedLimit] at speed
    omega
  have : x 48 ≤ x 47 + 640 := tail 47 (by decide)
  have : x 49 ≤ x 48 + 640 := tail 48 (by decide)
  have : x 50 ≤ x 49 + 640 := tail 49 (by decide)
  unfold lost at *
  omega

/-- Right during the drop. Use both horizontal directions for the
first two grounded moves, then alternate with Right+B before
turning and jumping. Input indices count completed updates. -/
def controls (k : Nat) : Input :=
  let pad := match k with
    | 34 | 35 | 37 => 3
    | 36 | 38 => 65
    | 39 => 2
    | _ => if k < 40 then 1 else if k < 48 then 129 else 128
  ⟨pad, 34 ≤ k && k ≤ 40, k < 34 || 40 ≤ k⟩

def play : Nat → Frame
  | 0 => { initial with air := true }
  | k+1 => (play k).next (controls k)

theorem witness : Opening (fun i ↦ (play i).x) play := by
  refine ⟨rfl,rfl,rfl,rfl,fun _ _ ↦ rfl,?_⟩
  intro i _
  have ready (k : Nat) : (play k).Ready := by
    induction k with
    | zero => simp [Frame.Ready,play,initial,NES.Velocity.bounded,NES.speedLimit,
        NES.Velocity.units,NES.signedByte]
    | succ k ih => exact (play k).ready_next (controls k) ih
  exact ⟨controls i,ready i,rfl,fun h ↦ by simp [controls,h]⟩

set_option maxRecDepth 16384 in
theorem optimal :
    (play 50).x = 23824 ∧ ∀ x s, Opening x s → x 0 ≤ 40*256 → x 50 ≤ (play 50).x := by
  have value : (play 50).x = 23824 := by decide +kernel
  refine ⟨value,?_⟩
  intro x s o start
  have h := o.cost
  unfold lost at h
  omega

end Speedrun.Warps.Drop
#print axioms Speedrun.Warps.Drop.Opening.cost
#print axioms Speedrun.Warps.Drop.witness
#print axioms Speedrun.Warps.Drop.optimal
