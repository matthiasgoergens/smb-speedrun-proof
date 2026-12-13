import Speedrun.TimerWrites

namespace Speedrun.Warps.WorldWrites
open Speedrun.Selector TimerWrites

def imageCode (ps : List Nat) (pc : Nat) :=
  ((fetch ps (pc-0x8000)).getD 256)%256

namespace JumpEngine

def stack (pc : Nat) (tail : List Byte) :=
  BitVec.ofNat 8 (pc+2) :: BitVec.ofNat 8 ((pc+2)/256) :: tail

def pointer (pc : Nat) :=
  (BitVec.ofNat 8 (pc+2)).toNat + 256*(BitVec.ofNat 8 ((pc+2)/256)).toNat

def inc (v : Byte) := BitVec.ofNat 8 (v.toNat + 1)

def address (pc : Nat) (y : Byte) := (pointer pc + y.toNat)%65536

def byte (r : ROM) (pc : Nat) (y : Byte) :=
  BitVec.ofNat 8 (r (address pc y))

/-- Y increments between the low and high reads. The second offset
can wrap to zero even though the pointer itself does not wrap. -/
def target (r : ROM) (pc : Nat) (y : Byte) :=
  (byte r pc y).toNat + 256*(byte r pc (inc y)).toNat

def dispatch (r : ROM) (pc : Nat) (s : CPU) (x : Byte) (tail : List Byte) (test : Nat → Bool) :=
  execute r (.before 0x8e16)
    (fun t => test ((t.ram 6).toNat + 256*(t.ram 7).toNat))
    13 0x8e04 s x (stack pc tail)

def covers (pc : Nat) := 0x8000 ≤ pointer pc ∧ pointer pc ≤ 0xff00

def Engine (r : ROM) :=
  r 0x8e16 = 0x6c ∧ r 0x8e17 = 6 ∧ r 0x8e18 = 0 ∧
  ∀ pc, covers pc → ∀ s x tail test,
    dispatch r pc s x tail test = test (target r pc (inc (s.a <<< 1)))

theorem readPRG (r : ROM) (post : CPU → Bool) (pc : Nat) (s : CPU) (x : Byte) (tail : List Byte) (fuel : Nat)
    (op : r pc = 0xb1) (zp : r (pc+1) = 4) (before : pc ≠ 0x8e16)
    (ptr : (s.ram 4).toNat + 256*(s.ram 5).toNat = pointer caller) (bound : covers caller) :
    execute r (.before 0x8e16) post (fuel+1) pc s x tail =
      execute r (.before 0x8e16) post fuel (pc+2) (s.lda (byte r caller s.y)) x tail := by
  have hi : address caller s.y ≥ 0x8000 := by
    unfold address
    unfold covers at bound
    have := s.y.isLt
    omega
  rw [execute,ite_eq_right (by simp [Ne.symm before]),op,zp]
  dsimp only
  rw [show (4+1)%256 = 5 by decide,ptr]
  change (if address caller s.y ≥ 0x8000 then
      execute r (.before 0x8e16) post fuel (pc+2) (s.lda (byte r caller s.y)) x tail
    else if address caller s.y < 0x800 then
      execute r (.before 0x8e16) post fuel (pc+2) (s.lda (s.ram (address caller s.y))) x tail
    else false) = _
  exact ite_eq_left hi

/-- Scan all PRG offsets for JSR $8E04, including any inside data.
Allow even offsets too, so the ASL parity need not be assumed. -/
def checkCall (ps : List Nat) (pc w : Nat) :=
  w != 0x8e0420 || (decide (0x8000 ≤ pointer pc ∧ pointer pc ≤ 0xff00) &&
    (List.range 256).all (fun y => target (imageCode ps) pc (BitVec.ofNat 8 y) != 0xa61d))

def Reaches (ps : List Nat) (dest : Nat) :=
  ∃ i s x tail, fetch ps i = some 0x8e0420 ∧
    ∀ test, dispatch (imageCode ps) (0x8000+i) s x tail test = test dest

theorem safe (audit : auditPages (checkCall ps) 0x8000 ps = true)
    (code : Engine (imageCode ps)) (h : Reaches ps dest) : dest ≠ 0xa61d := by
  obtain ⟨i,s,x,tail,read,run⟩ := h
  have checked := verified audit read
  simp only [checkCall,bne_self_eq_false,Bool.false_or,Bool.and_eq_true,
    decide_eq_true_eq] at checked
  let y := inc (s.a <<< 1)
  have pass := List.all_eq_true.mp checked.2 y.toNat (List.mem_range.mpr y.isLt)
  simp only [BitVec.ofNat_toNat] at pass
  have out := run (fun t => t != 0xa61d)
  rw [code.2.2.2 _ checked.1] at out
  exact bne_iff_ne.mp (out.symm.trans pass)

end JumpEngine
end Speedrun.Warps.WorldWrites
