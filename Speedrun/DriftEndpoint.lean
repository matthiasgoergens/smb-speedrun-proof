import Speedrun.NineDrift

namespace Speedrun.Warps.Skid
open BurstSteps

private theorem ordinary (steps : BurstSteps x v f 201 b) (slow : v 201 ≤ 255)
    (lo : 201 ≤ t) (hi : t < b) (time : t ≤ 211) :
    (256 ≤ v (t+1) → x (t+1)-x t ≤ 16*((335 + 416*((t:Int)+1-201))/256)) ∧
    (v (t+1) ≤ 255 → x (t+1)-x t ≤ 256) := by
  have speed := (steps.speed (Nat.le_refl _) slow
    (by omega : 201+(t+1-201) ≤ b) (by omega)).1
  have move := steps.move (Nat.le_refl _) slow (by omega : 201+(t-201) < b) (by omega)
  rw [show 201+(t+1-201) = t+1 by omega] at speed
  rw [show 201+(t-201) = t by omega] at move
  unfold ceiling at speed
  exact ⟨fun h ↦ by have := move.2.1 h; omega,move.1⟩

/-- Running without a reset through 205 loses at least 304 on moves
203 and 204. The last two moves can earn back at most 16 and 48. -/
theorem BurstSteps.earlyReset (steps : BurstSteps x v f 201 b) (slow : v 201 ≤ 255)
    (time : j = 211 ∨ j = 212) (endpt : j ≤ b)
    (gain : 256*((j:Int)-203)-223 ≤ x j-x 203) :
    ∃ r, 203 ≤ r ∧ r ≤ 205 ∧ v r ≤ 255 := by
  apply Classical.byContradiction
  intro none
  have fast (r : Nat) (l : 203 ≤ r) (h : r ≤ 205) : 256 ≤ v r := by
    have : ¬ v r ≤ 255 := fun le ↦ none ⟨r,l,h,le⟩
    omega
  have first := (ordinary steps slow (t := 203) (by decide) (by omega) (by decide)).1
    (fast 204 (by decide) (by decide))
  have second := (ordinary steps slow (t := 204) (by decide) (by omega) (by decide)).1
    (fast 205 (by decide) (by decide))
  have middle (k : Nat) (lo : 205 ≤ k) (hi : k ≤ 210) :
      x k - x 205 ≤ 256*((k:Int)-205) := by
    induction lo with
    | refl => omega
    | @step t l ih =>
      change 205 ≤ t at l
      have := ih (by omega)
      have step := steps.early (Nat.le_refl _) slow (by omega : 201+(t-201) < b) (by omega)
      rw [show 201+(t-201) = t by omega] at step
      rw [Nat.succ_eq_add_one]
      omega
  have := middle 210 (by decide) (by decide)
  have pen := ordinary steps slow (t := 210) (by decide) (by omega) (by decide)
  have a : x 211 - x 210 ≤ 272 := by simp only [Nat.reduceAdd] at pen; omega
  simp only [Nat.reduceAdd] at first second
  rcases time with rfl | rfl
  · omega
  have last := ordinary steps slow (t := 211) (by decide) (by omega) (by decide)
  simp only [Nat.reduceAdd] at last
  omega

theorem BurstSteps.endpointCap (steps : BurstSteps x v f 201 b) (slow : v 201 ≤ 255)
    (time : j = 211 ∨ j = 212) (endpt : j ≤ b)
    (gain : 256*((j:Int)-203)-223 ≤ x j-x 203) :
    DriftCapAt x 202 j := by
  obtain ⟨r,l,h,reset⟩ := steps.earlyReset slow time endpt gain
  intro t lo hi
  by_cases early : t < r
  · have step := steps.early (Nat.le_refl _) slow (by omega : 201+(t-201) < b) (by omega)
    rwa [show 201+(t-201) = t by omega] at step
  have step := steps.early (by omega : 201 ≤ r) reset (by omega : r+(t-r) < b) (by omega)
  rwa [show r+(t-r) = t by omega] at step

theorem RapidDrift.fromPrefix (length : stop = 210 ∨ stop = 211)
    (code : WorldStore.ContactCode rom) (air : Air.Code rom) (strip : StripCode rom)
    (offset : OffsetCode rom) (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x 200 b) (edge : 120000 ≤ x 201)
    (path : RapidDrift stop rom x s y u) (motion : FreezeSearch.MotionPrefix x 200 b)
    (time : stop+1 ≤ b) (before : x 203 ≤ 120031) :
    x (stop+1) < ((stop:Int)+266)*256 := by
  apply Int.lt_of_not_ge
  intro far
  obtain ⟨v,f,slow,steps⟩ := motion
  have cap := steps.endpointCap slow (j := stop+1) (by omega) (by omega) (by omega)
  exact (Int.not_lt.mpr far)
    (path.deadline length code air strip offset start opening candidate edge cap before)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.BurstSteps.endpointCap
