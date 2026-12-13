import Speedrun.RetreatSpeed

namespace Speedrun.Warps.Skid
open Selector NES Offsets World11.Accel

/-- The saved magnitude may have any initial value. On the opening
steps, link a bypass at the CPU to the same bypass in the frame model.
Slow calls need no observation. -/
def DropCache (rom : ROM) (x : Nat → Int) (s : Nat → Frame) (j : Nat) (saved : Byte) :=
  34 ≤ j ∧ j ≤ 200 ∧
  ∃ m : Nat → Byte, m j = saved ∧
    ∀ t, 34 ≤ t → t < j → 432 ≤ x (t+1) - x t →
      ∃ air raw, ApproachMove rom (x t) (x (t+1)) (m t) (m (t+1)) air raw ∧
        (t < 50 → air = true → raw = 0 →
          ∃ pad : Input, (s t).next pad = s (t+1) ∧ pad.air = true ∧ pad.mask.val = 0)

private theorem dropGain (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x 200 b) (edge : 120000 ≤ x 201)
    (lo : 47 ≤ i) (hi : i < 200) : 432 ≤ x (i+1) - x i := by
  have early := opening.cost47
  have cap := candidate.2.2.2
  have time := candidate.1.2.2.1
  have hit := candidate.1.1
  have before := mono cap lo (by omega)
  have after := mono cap (by omega : i+1 ≤ 200) (by omega)
  unfold lost at *
  simp only [Nat.reduceAdd] at hit
  omega

theorem DropCache.high (code : MotionCode rom) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x 200 b)
    (edge : 120000 ≤ x 201) (time : 48 ≤ j)
    (cache : DropCache rom x s j saved) : 27 ≤ saved.toNat := by
  obtain ⟨_,hi,m,rfl,calls⟩ := cache
  have safe (i : Nat) (lo : 34 ≤ i) (endpt : i < j) : 2048 ≤ x i := by
    have bound := mono candidate.2.2.2 (by omega : i ≤ 201)
      (by have := candidate.1.2.2.1; omega)
    unfold lost at bound
    omega
  have gain (i : Nat) (lo : 47 ≤ i) (endpt : i < j) :=
    dropGain start opening candidate edge lo (by omega : i < 200)
  have fromDrop (i : Nat) (lo : 34 ≤ i) (endpt : i ≤ j) (early : i ≤ 50)
      (fast : 27*256 ≤ (s i).velocity.units) : 27 ≤ (m i).toNat := by
    induction lo with
    | refl =>
      have := opening.fall.2.1
      omega
    | @step t prior ih =>
      change 34 ≤ t at prior
      rw [Nat.succ_eq_add_one] at *
      have dx : x (t+1) = x t + 16*((s (t+1)).velocity.units/256) := by
        obtain ⟨pad,_,eq,_⟩ := opening.steps t early
        rw [← opening.pos (t+1) early,← opening.pos t (by omega),← eq]
        rfl
      obtain ⟨air,raw,move,link⟩ := calls t prior endpt (by omega)
      rcases move.refresh code (safe t prior endpt) (by omega) with high | ⟨fly,neutral,eq⟩
      · exact high
      obtain ⟨pad,step,airborne,zero⟩ := link early fly neutral
      have keep : (s (t+1)).velocity = (s t).velocity := by
        rw [← step]
        simp [Frame.next,Frame.nextVelocity,Frame.base,Frame.skid,airborne,zero]
      rw [keep] at fast
      rw [← eq]
      exact ih (by omega) (by omega) fast
  have init : 27 ≤ (m 48).toNat := by
    apply fromDrop 48 (by decide) time (by decide)
    have dx : x 48 = x 47 + 16*((s 48).velocity.units/256) := by
      obtain ⟨pad,_,eq,_⟩ := opening.steps 47 (by decide)
      rw [← opening.pos 48 (by decide),← opening.pos 47 (by decide),← eq]
      rfl
    have step : 432 ≤ x 48 - x 47 := gain 47 (by decide) time
    omega
  suffices ∀ i, 48 ≤ i → i ≤ j → 27 ≤ (m i).toNat from this j time (by omega)
  intro i lo
  induction lo with
  | refl => exact fun _ ↦ init
  | @step t prior ih =>
    change 48 ≤ t at prior
    intro endpt
    obtain ⟨_,_,move,_⟩ := calls t (by omega) endpt (gain t (by omega) endpt)
    rcases move.refresh code (safe t (by omega) endpt) (gain t (by omega) endpt) with
      high | ⟨_,_,eq⟩
    · exact high
    rw [Nat.succ_eq_add_one,← eq]
    exact ih (by omega)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.DropCache.high
