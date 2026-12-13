import Speedrun.RetreatBand

namespace Speedrun.Warps.Skid
open Selector NES Offsets

/-- A near-edge impact spends at least 256 on the impact itself,
leaving at most 208 of the running budget on all prior moves. -/
theorem retreatApproach (start : x 0 ≤ 40*256) (opening : Drop.Opening x s)
    (candidate : FourTwo.Contender x 200 b) (edge : 120000 ≤ x 201)
    (lo : 50 ≤ i) (hi : i < 200) :
    2048 ≤ x i ∧ 432 ≤ x (i+1) - x i := by
  have early := opening.cost
  have cap := candidate.2.2.2
  have time := candidate.1.2.2.1
  have hit := candidate.1.1
  have before := mono cap lo (by omega)
  have after := mono cap (by omega : i+1 ≤ 200) (by omega)
  have move := cap i (by omega)
  unfold lost at *
  simp only [Nat.reduceAdd] at hit
  omega

/-- Observe the saved magnitude after position integration. Subsequent
corrections may reduce X. Preserve just the cache between calls. -/
def ApproachMove (rom : ROM) (x z : Int) (before after : Byte) (air : Bool) (raw : Byte) :=
  ∃ (s : CPU) (reg : Byte) (buttons : Fin 4),
    coord s.ram = x ∧ s.ram 0x700 = before ∧ s.ram 12 = raw ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧ (s.ram 0x456).toNat < 128 ∧
    motion rom air s reg (fun m _ ↦ decide (m 0x700 = after ∧ z ≤ coord m)) = true

private theorem travelHigh (code : MotionCode rom) (s : CPU) (reg : Byte)
    (safe : 2048 ≤ coord s.ram) (gain : 432 ≤ z - coord s.ram)
    (seen : moveCheck rom s reg (fun m _ ↦ decide (m 0x700 = after ∧ z ≤ coord m)) = true) :
    s.ram 0x700 = after ∧ 27 ≤ (magnitude (s.ram 0x57)).toNat := by
  rw [move_model code.entry code.move] at seen
  by_cases skip : s.ram 0x70e = 0
  case neg =>
    simp only [finalRAM,skip,↓reduceIte,decide_eq_true_eq] at seen
    omega
  simp only [finalRAM,skip,↓reduceIte,show (0 : Byte).toFin = 0 by rfl,
    PlayerX.playerMove,decide_eq_true_eq] at seen
  let p := position s.ram
  let v := (s.ram 0x57).toFin
  have finish : z ≤ (p.move v).1.position.units := by
    simpa [coord,moveOutput,moved,position,write,p,v] using seen.2
  have beginPos : p.position.units = coord s.ram := rfl
  have travel := (p.move_correct v).1
  rw [HorizontalPosition.integrate_units] at travel
  have speed : -128 ≤ signedByte v ∧ signedByte v ≤ 127 := by
    unfold signedByte
    split <;> omega
  have forward : 27 ≤ signedByte v := by omega
  refine ⟨seen.1,?_⟩
  change 27 ≤ (signedByte v).natAbs % 256
  omega

theorem ApproachMove.refresh (code : MotionCode rom)
    (move : ApproachMove rom x z before after air raw)
    (safe : 2048 ≤ x) (gain : 432 ≤ z - x) :
    27 ≤ after.toNat ∨ (air = true ∧ raw = 0 ∧ before = after) := by
  obtain ⟨s,reg,buttons,rfl,rfl,rfl,filter,cap,seen⟩ := move
  rw [motion_calls code.calls] at seen
  split at seen
  · rename_i coast
    simp only [facing,coast.1,true_or,↓reduceIte] at seen
    exact .inr ⟨coast.1,coast.2,(travelHigh code _ reg safe gain seen).1⟩
  have same (j : Nat) (h : j ≠ 0x33) : facing s.ram air j = s.ram j := by
    unfold facing
    split <;> simp [write,h]
  have mask : (s.ram 12 &&& facing s.ram air 0x490).toNat = buttons.val := by
    rw [same _ (by decide)]; exact filter
  have right : (facing s.ram air 0x456).toNat < 128 := by
    rw [same _ (by decide)]; exact cap
  rw [friction_model code.friction _ buttons _ mask right] at seen
  have keep (w : Velocity) : coord (saveVelocity (facing s.ram air) w) = coord s.ram := by
    simp [coord,position,saveVelocity,write,same]
  dsimp only at seen
  obtain ⟨eq,bound⟩ := travelHigh code _ reg (by rw [keep]; exact safe)
    (by rw [keep]; exact gain) seen
  left
  rw [← eq]
  exact bound

/-- A suffix of the approach before take-off. Start at any known
high magnitude or include one call that cannot take the bypass. -/
def ApproachCache (rom : ROM) (x : Nat → Int) (saved : Byte) :=
  ∃ (p j : Nat) (m : Nat → Byte) (air : Nat → Bool) (raw : Nat → Byte),
    50 ≤ p ∧ p ≤ j ∧ j ≤ 200 ∧ m j = saved ∧
    (∀ t, p ≤ t → t < j → ApproachMove rom (x t) (x (t+1)) (m t) (m (t+1)) (air t) (raw t)) ∧
    (27 ≤ (m p).toNat ∨ ∃ t, p ≤ t ∧ t < j ∧ (air t = false ∨ raw t ≠ 0))

theorem ApproachCache.high (code : MotionCode rom) (start : x 0 ≤ 40*256)
    (opening : Drop.Opening x s) (candidate : FourTwo.Contender x 200 b)
    (edge : 120000 ≤ x 201) (cache : ApproachCache rom x saved) : 27 ≤ saved.toNat := by
  obtain ⟨p,j,m,air,raw,lo,order,hi,rfl,calls,seed⟩ := cache
  have refresh (t : Nat) (l : p ≤ t) (h : t < j) := by
    obtain ⟨safe,gain⟩ := retreatApproach start opening candidate edge (by omega : 50 ≤ t) (by omega)
    exact (calls t l h).refresh code safe gain
  obtain ⟨i,li,ij,initial⟩ : ∃ i, p ≤ i ∧ i ≤ j ∧ 27 ≤ (m i).toNat := by
    rcases seed with good | ⟨t,l,h,active⟩
    · exact ⟨p,by omega,order,good⟩
    refine ⟨t+1,by omega,h,?_⟩
    rcases refresh t l h with good | ⟨fly,neutral,_⟩
    · exact good
    simp [fly,neutral] at active
  suffices ∀ k, i ≤ k → k ≤ j → 27 ≤ (m k).toNat from this j ij (by omega)
  intro k le
  induction le with
  | refl => exact fun _ ↦ initial
  | @step t lt ih =>
    intro bound
    change i ≤ t at lt
    rcases refresh t (by omega) bound with good | ⟨_,_,eq⟩
    · exact good
    rw [Nat.succ_eq_add_one,← eq]
    exact ih (by omega)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.ApproachCache.high
#print axioms Speedrun.Warps.Skid.ApproachMove.refresh
