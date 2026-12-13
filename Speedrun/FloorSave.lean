import Speedrun.FloorIndirect

namespace Speedrun.Warps.Skid.PadMotion.Sites.FloorFlow
open Selector

/-- At the block-buffer helper take any of the 32 columns.
The small-player head probe uses index 14. -/
def headRow (y : Byte) :=
  (arithmetic (mask (arithmetic y 18 true false).1 0xf0) 32 false true).1

structure SaveCode (rom : ROM) : Prop where
  column : ∀ (s : CPU) (i : Nat), i < 32 →
    execute rom (.rtsX 0) (fun t ↦ decide ((t.ram 6).toNat ≤ 223))
      16 0x9be1 {s with a := BitVec.ofNat 8 i} 0 [] = true
  row : ∀ (s : CPU) (test : Byte → Bool),
    execute rom (.before 0xe41a) (fun t ↦ test (t.ram 2)) 10 0xe40b (s.store 4 14) 0 [0] =
      test (headRow (s.ram 0xce))
  save : ∀ (s : CPU) (x : Byte) (test : Byte → Byte → Bool), x.toNat < 2 →
    execute rom (.before 0xbd0d) (fun t ↦ test (t.ram (0x3e4+x.toNat))
      (t.ram (0x3e6+x.toNat))) 7 0xbd02 s x [] = test (s.ram 2) (s.ram 6)

def Saved (rom : ROM) (m : RAM) (x : Byte) :=
  ∃ (s t u : CPU) (i : Nat), i < 32 ∧ 14 ≤ (t.ram 0xce).toNat ∧
    (t.ram 0xce).toNat < 190 ∧ t.ram 4 = 14 ∧
    (∀ test : Byte → Bool, execute rom (.rtsX 0) (fun z ↦ test (z.ram 6))
      16 0x9be1 {s with a := BitVec.ofNat 8 i} 0 [] = test (u.ram 6)) ∧
    (∀ test : Byte → Bool, execute rom (.before 0xe41a) (fun z ↦ test (z.ram 2))
      10 0xe40b t 0 [0] = test (u.ram 2)) ∧
    (∀ test : Byte → Byte → Bool, execute rom (.before 0xbd0d) (fun z ↦
      test (z.ram (0x3e4+x.toNat)) (z.ram (0x3e6+x.toNat))) 7 0xbd02 u x [] =
        test (m (0x3e4+x.toNat)) (m (0x3e6+x.toNat)))

unseal mask in
theorem Saved.away {x : Byte} (code : SaveCode rom) (slot : x.toNat < 2)
    (call : Saved rom m x) : savedAddress m x.toNat < 0x68d := by
  obtain ⟨s,t,u,i,idx,lo,hi,head,col,row,save⟩ := call
  have bound := code.column s i idx
  rw [col (fun b ↦ decide (b.toNat ≤ 223)),decide_eq_true_eq] at bound
  have h := code.row t (fun b ↦ decide (b.toNat ≤ 160))
  rw [sameStore _ _ _ head,row (fun b ↦ decide (b.toNat ≤ 160)),decide_eq_decide] at h
  have offset := (show ∀ y : Byte, 14 ≤ y.toNat → y.toNat < 190 →
    (headRow y).toNat ≤ 160 by decide +kernel) _ lo hi
  have low := h.mpr offset
  have check := code.save u x (fun a b ↦ decide (a.toNat+b.toNat ≤ 383)) slot
  rw [save (fun a b ↦ decide (a.toNat+b.toNat ≤ 383)),decide_eq_decide] at check
  have := check.mpr (by omega)
  unfold savedAddress
  omega

theorem Trace.saved {s : CPU} {x : Byte} {t : RAM} (code : IndirectCode rom) (head : SaveCode rom)
    (prev : Trace ps m s.ram) (slot : x.toNat < 2) (call : Saved rom s.ram x)
    (restore : execute rom (.before 0xbef6) (fun z ↦ z.ram 0x68d == t 0x68d)
      10 0xbee2 s x [] = true) : Trace ps m t := by
  have low := call.away head slot
  rw [code.restore s x (fun b ↦ b == t 0x68d) slot] at restore
  dsimp only at restore
  rw [ite_eq_left (by omega),ite_eq_right (by omega),beq_iff_eq] at restore
  exact prev.tile (.inl restore.symm)

end Speedrun.Warps.Skid.PadMotion.Sites.FloorFlow
#print axioms Speedrun.Warps.Skid.PadMotion.Sites.FloorFlow.Trace.saved
