import Speedrun.PadBlock

namespace Speedrun.Selector
open World11.Accel NES

def prepare (m : RAM) : RAM :=
  let p := m 0x6fc
  let lr := p &&& 3
  let ud := p &&& 12
  let saved := write (write (write m 10 (p &&& 192)) 12 lr) 11 ud
  if ud &&& 4 ≠ 0 ∧ m 0x1d = 0 ∧ lr ≠ 0 then write (write saved 12 0) 11 0
  else saved

theorem prepare_exact {rom : ROM} (code : PadBlock rom) (s : CPU)
    (engine : s.ram 14 ≠ 11) (land : s.ram 0x74e ≠ 0) (post : RAM → Bool) :
    run rom (some (0xb12b,0xb329)) post 32 0xb0e9 s = post (prepare s.ram) := by
  rw [code]
  simp only [choose,equal,inv,mask,saveTree,prepare,beq_iff_eq]
  grind

private theorem pad_bits (p : Byte) :
    ((p &&& 192 &&& 64) != 0) = (p.toNat / 64 % 2 == 1) ∧
    ((p &&& 12 &&& 4) ≠ 0 ↔ p.toNat / 4 % 2 = 1) ∧
    (p &&& 3).toNat = p.toNat % 4 := by
  revert p
  decide +kernel

theorem inputs (m : RAM) (i : Input) (pad : (m 0x6fc).toNat = i.pad)
    (ground : (m 0x1d = 0 ↔ i.grounded = true)) :
    (prepare m 12).toNat = i.mask.val ∧
    ((prepare m 10 &&& 64) != 0) = (i.pad / 64 % 2 == 1) := by
  obtain ⟨ab,down,lr⟩ := pad_bits (m 0x6fc)
  rw [pad] at ab down lr
  unfold prepare Input.mask
  split <;> split <;> simp only [write, ↓reduceIte] <;> grind

theorem direction_model {rom : ROM} (code : DirectionBlock rom)
    (s : CPU) (f : Frame) (i : Input)
    (speed : (s.ram 0x57).toNat = (f.nextVelocity i).speed.val)
    (old : (s.ram 0x45).toNat = if f.skid i then f.face else f.moving)
    (post : RAM → Bool) :
    run rom (some (0xb14c,0xaf93)) post 7 0xb141 s =
      post (write s.ram 0x45 (BitVec.ofNat 8 (f.next i).moving)) := by
  rw [code]
  have unchanged : write s.ram 0x45 (s.ram 0x45) = s.ram := by
    funext j
    simp [write]
    grind
  have value : (f.next i).moving =
      if (s.ram 0x57).toNat = 0 then (s.ram 0x45).toNat
      else if (s.ram 0x57).toNat < 128 then 1 else 2 := by
    simp only [Frame.next,Velocity.units,signedByte,← old,← speed]
    repeat' split
    all_goals omega
  simp only [value,choose,inv,equal,beq_iff_eq,← BitVec.toNat_inj,
    BitVec.msb_eq_decide]
  by_cases zero : (s.ram 0x57).toNat = 0
  · simp [zero,unchanged]
  · by_cases pos : (s.ram 0x57).toNat < 128
    · simp [zero,pos,show ¬128 ≤ (s.ram 0x57).toNat by omega]
    · simp [zero,pos,show 128 ≤ (s.ram 0x57).toNat by omega]

end Speedrun.Selector

#print axioms Speedrun.Selector.direction_model
