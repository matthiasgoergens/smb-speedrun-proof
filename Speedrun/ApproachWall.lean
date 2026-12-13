import Speedrun.DropCache

namespace Speedrun.Warps.Skid
open Selector NES

/-- Preserve horizontal position, the speed byte and the saved magnitude
up to the wall handler. The side and all other inputs are unrestricted. -/
def ApproachWall (rom : ROM) (x z : Int) (before after : Byte) (air : Bool) (raw : Byte) :=
  ∃ (s t : CPU) (reg : Byte) (buttons : Fin 4),
    coord s.ram = x ∧ s.ram 0x700 = before ∧ s.ram 12 = raw ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧
    (velocity s.ram).bounded false ∧
    (∃ mode fast intro turn, limits s.ram = physics false mode fast intro turn) ∧
    (∀ test : Int → Int → Byte → Bool,
      motion rom air s reg (fun m _ ↦ test (coord m) (signedByte (velocity m).speed) (m 0x700)) =
        test (coord t.ram) (signedByte (velocity t.ram).speed) (t.ram 0x700)) ∧
    (∀ test : Int → Byte → Bool,
      check rom (fun m ↦ test (coord m) (m 0x700)) 36 0xdf4b t = test z after)

private theorem wallCache (wall : ImpedeBlock rom) (s : CPU) (test : Byte → Bool) :
    check rom (fun m ↦ test (m 0x700)) 36 0xdf4b s = test (s.ram 0x700) := by
  rw [wall]
  simp only [choose,show ∀ n side, blockSide n side 0x700 = n 0x700 from fun _ _ ↦ rfl,
    show ∀ n a b, push n a b 0x700 = n 0x700 from fun _ _ _ ↦ rfl,ite_self]

/-- Only net gains above one pixel matter. A forward correction on
a stopped or retreating player cannot produce such a gain. -/
private theorem rawBound (p : PlayerX) (speed spring : Fin 256) (side : Bool)
    (lo : -40 ≤ signedByte speed) (hi : signedByte speed ≤ 40)
    (left : 2048 ≤ p.position.units) (right : p.position.units ≤ 16000000)
    (final : ((p.playerMove speed spring).1.position.units +
      collisionCorrection (signedByte speed) side) % 16777216 = z)
    (progress : 256 < z - p.position.units) : z ≤ (p.playerMove speed spring).1.position.units := by
  have eq := (p.move_correct speed).1
  rw [HorizontalPosition.integrate_units] at eq
  unfold PlayerX.playerMove collisionCorrection at *
  cases side <;> simp only [Bool.false_eq_true,↓reduceIte] at final <;>
    repeat' split at final
  all_goals simp_all only [↓reduceIte] <;> omega

theorem ApproachWall.project (code : MotionCode rom) (wall : ImpedeBlock rom)
    (path : ApproachWall rom x z before after air raw)
    (left : 2048 ≤ x) (right : x ≤ 16000000) (progress : 256 < z-x) :
    ApproachMove rom x z before after air raw := by
  obtain ⟨s,t,reg,buttons,rfl,rfl,rfl,filter,bounded,table,move,hit⟩ := path
  obtain ⟨cap,lo,hi⟩ := nextSpeed_bounded air s buttons bounded table
  let w := nextSpeed s.ram air buttons
  let pos := ((position s.ram).playerMove w.speed (s.ram 0x70e).toFin).1.position.units
  let compare := fun (i v : Int) ↦ decide (i = pos ∧ v = signedByte w.speed)
  have step := motion_result code air s reg buttons filter cap
    (fun p v ↦ compare p.position.units (signedByte v.speed))
  have ok : compare (coord t.ram) (signedByte (velocity t.ram).speed) = true := by
    rw [← move (fun i v _ ↦ compare i v)]
    exact step.trans (decide_eq_true ⟨rfl,rfl⟩)
  obtain ⟨positionEq,speedEq⟩ := of_decide_eq_true ok
  have posOut := hit (fun i _ ↦ decide (i = z))
  have cacheOut := hit (fun _ b ↦ b == after)
  rw [impede_position wall t (by rw [speedEq]; exact lo) (fun i ↦ decide (i = z)),
    positionEq,speedEq] at posOut
  rw [wallCache wall t (fun b ↦ b == after)] at cacheOut
  have actual : z ≤ pos := rawBound _ _ _ _ lo hi left right
    (of_decide_eq_true (posOut.trans (decide_eq_true rfl))) progress
  refine ⟨s,reg,buttons,rfl,rfl,rfl,filter,cap,?_⟩
  rw [move (fun i _ b ↦ decide (b = after ∧ z ≤ i)),decide_eq_true_eq]
  exact ⟨beq_iff_eq.mp (cacheOut.trans (beq_self_eq_true _)),positionEq.symm ▸ actual⟩

/-- The room and contender supply the margins. A low-gain wall
correction, including any forward push, needs no CPU evidence. -/
theorem DropCache.ofWalls (code : PairCode rom) (start : x 0 ≤ 40*256)
    (candidate : FourTwo.Contender x 200 b) (edge : 120000 ≤ x 201)
    (lo : 34 ≤ j) (hi : j ≤ 200) (m : Nat → Byte)
    (calls : ∀ t, 34 ≤ t → t < j → 432 ≤ x (t+1) - x t →
      ∃ air raw, (ApproachMove rom (x t) (x (t+1)) (m t) (m (t+1)) air raw ∨
        ApproachWall rom (x t) (x (t+1)) (m t) (m (t+1)) air raw) ∧
        (t < 50 → air = true → raw = 0 →
          ∃ pad : World11.Accel.Input, (s t).next pad = s (t+1) ∧ pad.air = true ∧
            pad.mask.val = 0)) :
    DropCache rom x s j (m j) := by
  refine ⟨lo,hi,m,rfl,?_⟩
  intro t low high gain
  obtain ⟨air,raw,path,link⟩ := calls t low high gain
  refine ⟨air,raw,?_,link⟩
  rcases path with direct | wall
  · exact direct
  have time := candidate.1.2.2.1
  have bound := Offsets.mono candidate.2.2.2 (Nat.zero_le t) (by omega)
  have remain := Offsets.mono candidate.2.2.2 (by omega : t ≤ 201) (by omega)
  unfold Offsets.lost at bound remain
  exact wall.project code.movement code.wall (by omega) (by omega) (by omega)

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.DropCache.ofWalls
#print axioms Speedrun.Warps.Skid.ApproachWall.project
