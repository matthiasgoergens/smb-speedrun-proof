import Speedrun.AreaRun
import Speedrun.Palette
import Speedrun.GraphicsPath

namespace Speedrun.Selector.Queue

structure Code (r : ROM) (bg hs pcs : List Nat) : Prop where
  graphics : Graphics.Code r bg hs pcs
  reset : QueueReset.Code r
  parser : AreaCycle.Code r
  helpers : ∃ objects draws, AreaWrites.Code r objects draws
  palette : Palette.Code r
  draw : 0x8a6d ∈ pcs
  field : 0x8f11 ∈ pcs

/-- Forget the rest of RAM between writes. A queued block draw and
one numeric field have different entry points and different costs. -/
inductive Batch (r : ROM) : Byte → Byte → Nat → Nat → Prop where
  | nil : Batch r b b 0 0
  | draw : (m 0x753).toNat ≤ 1 → Graphics.Run r 0x8a6d m s n t →
      Batch r (n 0x300) b d f → Batch r (m 0x300) b (d+1) f
  | field : (m 0x753).toNat ≤ 1 → Graphics.Run r 0x8f11 m s n t →
      Batch r (n 0x300) b d f → Batch r (m 0x300) b d (f+1)

private theorem writer (code : Code r bg hs pcs) (entry : a = 0x8a6d ∨ a = 0x8f11)
    (player : (m 0x753).toNat ≤ 1) (tr : Graphics.Run r a m s n t)
    (room : (m 0x300).toNat + Graphics.cost a ≤ 140) :
    (n 0x300).toNat ≤ (m 0x300).toNat + Graphics.cost a := by
  have mem : a ∈ pcs := by rcases entry with rfl|rfl; exact code.draw; exact code.field
  have ready : Score.Ready a m := by
    intro i hi
    have eq : i = 0x753 := by
      rcases entry with rfl|rfl <;> change i ∈ [0x753] at hi <;> simpa using hi
    subst i
    exact player
  have ind := code.graphics.index.index
  simp only [Index.checked,Bool.and_eq_true,beq_iff_eq] at ind
  exact (Graphics.project code.graphics.index.blocks code.graphics.score
    code.graphics.widths code.graphics.draws ind.1 code.graphics.index.jump tr mem ready
    (by rcases entry with rfl|rfl <;> trivial) (fixed := false)
    (by rcases entry with rfl|rfl <;> decide)
    (by rcases entry with rfl|rfl <;> trivial) room).2.1

theorem batch (code : Code r bg hs pcs) (tr : Batch r a b d f)
    (room : a.toNat + 10*d + 9*f ≤ 140) : b.toNat ≤ a.toNat + 10*d + 9*f := by
  induction tr with
  | nil => omega
  | draw player tr _ ih =>
    have h := writer code (.inl rfl) player tr (by rw [show Graphics.cost 0x8a6d = 10 by decide]; omega)
    rw [show Graphics.cost 0x8a6d = 10 by decide] at h
    specialize ih (by omega)
    omega
  | field player tr _ ih =>
    have h := writer code (.inr rfl) player tr (by rw [show Graphics.cost 0x8f11 = 9 by decide]; omega)
    rw [show Graphics.cost 0x8f11 = 9 by decide] at h
    specialize ih (by omega)
    omega

def phase (m : RAM) := (mask (m 9) 7).toNat

/-- A frame may omit palette rotation, or run it at any point among
the queued writers. Other code must preserve the cursor. -/
inductive Updates (r : ROM) (m : RAM) : Byte → Nat → Nat → Prop where
  | plain : Batch r (m 0x300) b d f → Updates r m b d f
  | colour (s : CPU) : phase s.ram = phase m →
      Batch r (m 0x300) (s.ram 0x300) d f → Palette.Run r s x →
      Batch r x b d' f' → Updates r m b (d+d') (f+f')

theorem updates (code : Code r bg hs pcs) (tr : Updates r m b d f)
    (room : (m 0x300).toNat + 10*d + 9*f + 7 ≤ 140) :
    b.toNat ≤ (m 0x300).toNat + 10*d + 9*f + (if phase m = 0 then 7 else 0) := by
  cases tr with
  | plain tr => have := batch code tr (by omega); omega
  | colour s eq pre pal post =>
    have first := batch code pre (by omega)
    have mid := Palette.exactCursor code.palette pal
    have inc : (if Palette.due s.ram then 7 else 0) ≤
        (if phase m = 0 then 7 else 0) := by
      split
      · rename_i due
        simp [Palette.due] at due
        rw [← eq]
        simp [phase,due.1]
      · omega
    have cap : (if phase m = 0 then 7 else 0) ≤ 7 := by split <;> omega
    have last := batch code post (by omega)
    omega

end Speedrun.Selector.Queue
