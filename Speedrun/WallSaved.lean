import Speedrun.WallBytes
import Speedrun.StaleRelease

namespace Speedrun.Warps.Skid
open Selector NES

/-- Permit the saved magnitude to be read at wall exit. The speed
test concerns the earlier motion, before contact or clamping. -/
def SlowReport (rom : ROM) (s : CPU) (reg : Byte) (air : Bool) (after : Byte) :=
  motion rom air s reg (fun m _ ↦ decide (m 0x700 = after ∧ magnitude (m 0x57) < 25)) = true ∨
  (WallByteCode rom ∧ DirectionBlock rom ∧ ∃ (t : CPU) (m n : RAM),
    (∀ post : RAM → Bool, motion rom air s reg (fun r _ ↦ post r) = post t.ram) ∧
    -6144 ≤ (velocity t.ram).units ∧ (velocity t.ram).units < 6400 ∧
    (∀ post, run rom (.call 0xb14c 0xaf93) post 7 0xb141 t = post m) ∧
    WallBytes rom m n ∧ n 0x700 = after)

theorem SlowReport.read (path : SlowReport rom s reg air after) :
    motion rom air s reg (fun m _ ↦ decide (m 0x700 = after ∧ magnitude (m 0x57) < 25)) = true := by
  rcases path with seen | ⟨code,block,t,m,n,travel,lo,hi,update,wall,rfl⟩
  · exact seen
  have saved : t.ram 0x700 = m 0x700 := by
    have obs := update (fun r ↦ r 0x700 == t.ram 0x700)
    rw [block] at obs
    simp [choose,write] at obs
    grind
  rw [travel (fun r ↦ decide (r 0x700 = n 0x700 ∧ magnitude (r 0x57) < 25)),decide_eq_true_eq]
  refine ⟨saved.trans (wall.keep code).2.2,?_⟩
  simp only [velocity,Velocity.units] at lo hi
  have small : (signedByte (t.ram 0x57).toFin).natAbs < 25 := by omega
  simpa [magnitude,BitVec.lt_def,BitVec.toNat_ofNat,Nat.mod_eq_of_lt
    (show (signedByte (t.ram 0x57).toFin).natAbs < 256 by omega)] using small

def SlowObservation (rom : ROM) (before after : Byte) (air : Bool) (raw : Byte) :=
  ∃ (s : CPU) (reg : Byte) (buttons : Fin 4),
    s.ram 0x700 = before ∧ s.ram 12 = raw ∧
    (s.ram 12 &&& s.ram 0x490).toNat = buttons.val ∧ (s.ram 0x456).toNat < 128 ∧
    SlowReport rom s reg air after

theorem SlowObservation.move (obs : SlowObservation rom before after air raw) :
    SlowMove rom before after air raw := by
  obtain ⟨s,reg,b,init,dir,mask,cap,path⟩ := obs
  exact ⟨s,reg,b,init,dir,mask,cap,path.read⟩

#print axioms SlowObservation.move
end Speedrun.Warps.Skid
