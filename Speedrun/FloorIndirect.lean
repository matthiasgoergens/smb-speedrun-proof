import Speedrun.FloorFlow

namespace Speedrun.Warps.Skid.PadMotion.Sites.FloorFlow
open Selector

def literals : List (Nat × Byte) :=
  [(0xb9b3,0x26),(0xbd49,0x23),(0xbe33,0),(0xde1e,0),(0xe005,0)]

def pointer (s : CPU) :=
  ((s.ram 6).toNat + 256*(s.ram 7).toNat + s.y.toNat)%65536

def savedAddress (m : RAM) (slot : Nat) :=
  (m (0x3e6+slot)).toNat + 0x500 + (m (0x3e4+slot)).toNat

structure IndirectCode (rom : ROM) : Prop where
  literal : ∀ p v, (p,v) ∈ literals → ∀ (s : CPU) x (test : Byte → Bool),
    execute rom (.before (p+4)) (fun t ↦ test (t.ram 0x68d)) 3 p s x [] =
      if pointer s < 2048 then test (if 0x68d = pointer s then v else s.ram 0x68d) else false
  restore : ∀ (s : CPU) (x : Byte) (test : Byte → Bool), x.toNat < 2 →
    execute rom (.before 0xbef6) (fun t ↦ test (t.ram 0x68d)) 10 0xbee2 s x [] =
      let a := savedAddress s.ram x.toNat
      if a%65536 < 2048 then
        test (if 0x68d = a%65536 then s.ram (0x3e8+x.toNat) else s.ram 0x68d)
      else false

/-- Record only the floor byte, even when scratch RAM changes. -/
def Literal (rom : ROM) (m n : RAM) :=
  ∃ (p : Nat) (v : Byte) (s : CPU) (x : Byte), (p,v) ∈ literals ∧ s.ram = m ∧
    execute rom (.before (p+4)) (fun t ↦ t.ram 0x68d == n 0x68d) 3 p s x [] = true

theorem Trace.literal (code : IndirectCode rom) (prev : Trace ps m n)
    (call : Literal rom n t) : Trace ps m t := by
  obtain ⟨p,v,s,x,entry,rfl,seen⟩ := call
  rw [code.literal p v entry s x (fun b ↦ b == t 0x68d)] at seen
  have value : safe v = true := by
    simp [literals] at entry
    rcases entry with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> decide
  apply prev.tile
  split at seen
  · rw [beq_iff_eq] at seen
    rw [← seen]
    split <;> simp [value]
  contradiction

/-- The column byte and row are the saved block-buffer offsets.
Only a restore of the exact physical cell needs a tile check. -/
def Restore (rom : ROM) (m n : RAM) :=
  ∃ (s : CPU) (x : Byte) (col row : Nat), s.ram = m ∧ x.toNat < 2 ∧
    0x500 + (m (0x3e6+x.toNat)).toNat = Draw.address col 0 ∧
    (m (0x3e4+x.toNat)).toNat = 16*row ∧ row < 13 ∧
    (col%32 = 29 → row = 11 → safe (m (0x3e8+x.toNat)) = true) ∧
    execute rom (.before 0xbef6) (fun t ↦ t.ram 0x68d == n 0x68d) 10 0xbee2 s x [] = true

theorem Trace.restore (code : IndirectCode rom) (prev : Trace ps m n)
    (call : Restore rom n t) : Trace ps m t := by
  obtain ⟨s,x,col,row,rfl,slot,column,offset,height,value,seen⟩ := call
  rw [code.restore s x (fun b ↦ b == t 0x68d) slot] at seen
  dsimp only [savedAddress] at seen
  apply prev.tile
  split at seen
  · rw [beq_iff_eq] at seen
    rw [← seen]
    split
    · right
      unfold Draw.address at column
      have parity : col/16%2 = 1 := by omega
      rw [parity] at column
      exact value (by omega) (by omega)
    exact .inl rfl
  contradiction

end Speedrun.Warps.Skid.PadMotion.Sites.FloorFlow
#print axioms Speedrun.Warps.Skid.PadMotion.Sites.FloorFlow.Trace.literal
#print axioms Speedrun.Warps.Skid.PadMotion.Sites.FloorFlow.Trace.restore
