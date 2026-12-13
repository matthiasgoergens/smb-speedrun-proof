import Speedrun.DriftAverage

namespace Speedrun.Warps.FreezeSearch
open Offsets Skid Selector NES

/-- Observe at most sixteen updates after impact. No release
direction, end velocity or distance bound is required. -/
def MotionPrefix (x : Nat → Int) (a b : Nat) :=
  ∃ v f, v (a+1) ≤ (255 : Int) ∧ BurstSteps x v f (a+1) (min b (a+17))

theorem motionPrefix {v : Nat → Int} {f : Nat → Nat} (code : MotionCode rom) (wall : ImpedeBlock rom)
    (start : v (a+1) ≤ (255 : Int))
    (calls : ∀ i, a+1 ≤ i → i < b → i < a+17 →
      BurstCall rom (x i) (x (i+1)) (v i) (v (i+1)) (f i) (f (i+1))) :
    MotionPrefix x a b :=
  ⟨v,f,start,fun i lo hi ↦ (calls i lo (by omega) (by omega)).bound code wall⟩

/-- Supply movement and right-wall observations for impact itself.
A nonnegative incoming wall speed selects the backwards correction.
The lower position margins exclude coordinate wrap. -/
def Impact (rom : ROM) (before after z : Int) :=
  ∃ (s t : CPU) (air : Bool) (reg : Byte) (buttons : Fin 4),
    coord s.ram = before ∧ 640 ≤ before ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    (velocity s.ram).bounded false ∧
    (∃ mode fast intro turn, limits s.ram = physics false mode fast intro turn) ∧
    (∀ test : Int → Bool, motion rom air s reg (fun r _ ↦ test (coord r)) =
      test (coord t.ram)) ∧
    256 ≤ coord t.ram ∧ 0 ≤ (velocity t.ram).units ∧
    check rom (fun m ↦ decide (coord m = after ∧ (velocity m).units = z))
      36 0xdf4b (t.store 0 1) = true

theorem Impact.bounds (code : MotionCode rom) (wall : ImpedeBlock rom)
    (hit : Impact rom before after z) : after-before ≤ 384 ∧ z ≤ 255 := by
  obtain ⟨s,t,air,reg,buttons,rfl,left,filtered,bounded,table,same,margin,forward,seen⟩ := hit
  have raw := same (fun p ↦ decide (p - coord s.ram ≤ 640))
  have := of_decide_eq_true (raw.symm.trans
    (motion_cap code air s reg buttons filtered bounded table left))
  rw [right_wall wall t (fun p u _ ↦ decide (p = after ∧ u = z))] at seen
  simp only [ite_eq_right (Int.not_lt.mpr forward),decide_eq_true_eq] at seen
  omega

theorem SeriesWith.bumpMotion {v : Nat → Int} {f : Nat → Nat}
    (code : MotionCode rom) (wall : ImpedeBlock rom)
    (prev : SeriesWith x (MotionPrefix x) a u c)
    (impact : Impact rom (x a) (x (a+1)) (v (a+1)))
    (calls : ∀ i, a+1 ≤ i → i < b → i < a+17 →
      BurstCall rom (x i) (x (i+1)) (v i) (v (i+1)) (f i) (f (i+1)))
    (duration : a+2 ≤ b) (camera : w ≤ u - 1 + x (b+15)/256 - x (a+1)/256)
    (trace : Recovery.Trace x b 21 r g) :
    SeriesWith x (MotionPrefix x) (b+21) w (c+1) := by
  obtain ⟨hit,slow⟩ := impact.bounds code wall
  exact .bump prev hit (motionPrefix code wall slow calls) duration camera trace

theorem MotionPrefix.budget (segment : MotionPrefix x a b)
    (cap : ∀ i < b, x (i+1) ≤ x i + 640)
    (duration : a+2 ≤ b) (hit : x (a+1) - x a ≤ 384)
    (first : 8176 ≤ lost x a) (last : lost x (b+21) ≤ 21616)
    (trace : Recovery.Trace x b 21 v f) :
    b-a-1 ≤ 15 ∧ Average x a b := by
  obtain ⟨u,g,slow,steps⟩ := segment
  have short : b < a+17 := by
    apply Nat.lt_of_not_ge
    intro long
    have := steps.average slow (by omega : a+1+16 ≤ min b (a+17)) (by decide)
    have := mono cap (by omega : a+1+16 ≤ b) (Nat.le_refl b)
    have := (pairedRecovery trace).2
    unfold lost at *
    omega
  have endTime : a+1+(b-a-1) = b := by omega
  have bound := steps.average slow (by omega : a+1+(b-a-1) ≤ min b (a+17)) (by omega)
  rw [endTime] at bound
  unfold Average
  omega

theorem SeriesWith.projectMotion (path : SeriesWith x (MotionPrefix x) t lead count)
    (cap : ∀ i < t, x (i+1) ≤ x i + 640)
    (first : 8176 ≤ lost x 50) (last : lost x t ≤ 21616) :
    50 ≤ t ∧ Series x t lead count := by
  induction path with
  | start => exact ⟨by decide,.start⟩
  | @run a u c b w prev later scroll ih =>
    have := mono cap later (Nat.le_refl b)
    obtain ⟨lo,path⟩ := ih (fun i hi ↦ cap i (by omega)) (by omega)
    exact ⟨by omega,.run path later scroll⟩
  | @bump a u c b w v f prev hit segment duration camera trace ih =>
    have := mono cap (by omega : a ≤ b+21) (Nat.le_refl _)
    obtain ⟨lo,path⟩ := ih (fun i hi ↦ cap i (by omega)) (by omega)
    have := mono cap lo (by omega)
    have avg := segment.budget (fun i hi ↦ cap i (by omega)) duration hit (by omega) last trace
    exact ⟨by omega,.bump path hit avg.2 duration camera trace⟩

theorem RoomWith.projectMotion (room : RoomWith x (MotionPrefix x) n count)
    (opening : Drop.Opening x s) (short : n ≤ 576) : Room x n count := by
  obtain ⟨lead,path,scroll⟩ := room.series
  have := room.room
  have := room.start
  have := room.pipe
  have := opening.cost
  have brake := charge room.brake
  rw [show deficit stop 6 = 1936 by decide,show n-6+6 = n by omega] at brake
  refine ⟨room.start,room.opening,room.cap,room.room,⟨lead,?_,scroll⟩,room.brake,room.pipe⟩
  exact (path.projectMotion (fun i hi ↦ room.cap i (by omega))
    (by unfold lost at *; omega) (by unfold lost at *; omega)).2

end Speedrun.Warps.FreezeSearch
#print axioms Speedrun.Warps.FreezeSearch.motionPrefix
#print axioms Speedrun.Warps.FreezeSearch.RoomWith.projectMotion
#print axioms Speedrun.Warps.FreezeSearch.SeriesWith.bumpMotion
