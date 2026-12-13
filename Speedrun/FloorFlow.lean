import Speedrun.FloorWrites
import Speedrun.WorldWrites

namespace Speedrun.Warps.Skid.PadMotion.Sites.FloorFlow
open Selector TimerWrites WorldWrites

/-- Require documented execution to continue to the next foot
probe. Only constrain the successors of DEC abs,X, TXA and LDX
abs. Interrupts must return to the interrupted instruction stream.
Other opcodes may branch anywhere, except undocumented $33. -/
def follows (op pc dest : Nat) : Prop :=
  op ≠ 0x33 ∧ (op = 0xde ∨ op = 0xae → dest = pc+3) ∧
    (op = 0x8a → dest = pc+1)

inductive Continues (ps : List Nat) : Nat → Prop
  | feet : Continues ps 0xdcf6
  | next (read : fetch ps i = some w) (step : follows (w%256) (0x8000+i) dest)
      (tail : Continues ps dest) : Continues ps (0x8000+i)

def DeadEnd (ps : List Nat) :=
  imageCode ps 0xa410 = 0xde ∧ imageCode ps 0xa413 = 0x8a ∧
  imageCode ps 0xa414 = 0xae ∧ imageCode ps 0xa417 = 0x33

private theorem advance (run : Continues ps pc) (other : pc ≠ 0xdcf6) :
    ∃ dest, follows (imageCode ps pc) pc dest ∧ Continues ps dest := by
  cases run with
  | feet => contradiction
  | next read step tail => exact ⟨_,by simpa [imageCode,read] using step,tail⟩

theorem stuck (bytes : DeadEnd ps) (run : Continues ps 0xa410) : False := by
  obtain ⟨a,b,c,d⟩ := bytes
  obtain ⟨p,step,run⟩ := advance run (by decide)
  rw [a] at step
  have : p = 0xa413 := step.2.1 (.inl rfl)
  subst p
  obtain ⟨q,next,run⟩ := advance run (by decide)
  rw [b] at next
  have : q = 0xa414 := next.2.2 rfl
  subst q
  obtain ⟨r,last,run⟩ := advance run (by decide)
  rw [c] at last
  have : r = 0xa417 := last.2.1 (.inr rfl)
  subst r
  obtain ⟨_,fail,_⟩ := advance run (by decide)
  exact fail.1 d

/-- Check all documented absolute writes, including data, overlapping
decodes, every byte index and mirrors of internal RAM. -/
def review (pc w : Nat) :=
  let b := w/256
  let k := (0x68d + 2048 - b%2048)%2048
  match width (w%256) with
  | none => true
  | some hi =>
    b ≥ 8192 || hi < k || w%256 == 0x1e || w%256 == 0x5e ||
      pc == 0xa410 || !avoid pc

structure Code (ps : List Nat) : Prop where
  audit : auditPages review 0x8000 ps = true
  dead : DeadEnd ps
  blocked : ∀ pc, WorldWrites.Covered ps pc → avoid pc = true

theorem shift (code : Code ps) (read : fetch ps i = some w)
    (mode : width (w%256) = some hi) (index : k ≤ hi)
    (internal : (w/256+k)%65536 < 8192)
    (hit : (w/256+k)%65536%2048 = 0x68d)
    (entry : WorldWrites.Covered ps (0x8000+i)) (exit : Continues ps (0x8000+i)) :
    w%256 = 0x1e ∨ w%256 = 0x5e := by
  have byte : hi ≤ 255 := by
    unfold width at mode
    split at mode <;> simp_all only [Option.some.injEq,reduceCtorEq] <;> omega
  have size := small read
  have live : 0x8000+i ≠ 0xa410 := fun h ↦ stuck code.dead (h ▸ exit)
  have result := verified code.audit read
  simp only [review,mode,code.blocked _ entry,Bool.not_true,Bool.or_false,
    Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at result
  omega

/-- Keep only the effect of the two logical shifts. A write from
any other absolute instruction can supply an arbitrary value. -/
def effect (op : Nat) (old new : Byte) :=
  (op = 0x1e → new = old <<< 1) ∧ (op = 0x5e → new = old >>> 1)

/-- The floor byte $54 contains five consecutive bits 10101.
Logical shifts can discard bits or introduce zeroes at the ends,
but cannot introduce this pattern. -/
def safe (b : Byte) := (List.range 4).all fun i ↦ (b >>> i) &&& 31 != 21

private theorem shifts : ∀ b : Byte, safe b = true →
    safe (b <<< 1) = true ∧ safe (b >>> 1) = true := by decide +kernel

inductive Trace (ps : List Nat) (m : RAM) : RAM → Prop
  | start : Trace ps m m
  | other : Trace ps m n → NoRefill n t → Trace ps m t
  | tile : Trace ps m n → (t 0x68d = n 0x68d ∨ safe (t 0x68d) = true) → Trace ps m t
  | absolute (prev : Trace ps m n) (read : fetch ps i = some w)
      (mode : width (w%256) = some hi) (index : k ≤ hi)
      (internal : (w/256+k)%65536 < 8192)
      (address : a = (w/256+k)%65536%2048)
      (entry : WorldWrites.Covered ps (0x8000+i)) (exit : Continues ps (0x8000+i))
      (update : effect (w%256) (n a) b) : Trace ps m (write n a b)

theorem Trace.pattern (code : Code ps) (trace : Trace ps m n) (empty : safe (m 0x68d) = true) :
    safe (n 0x68d) = true := by
  induction trace with
  | start => exact empty
  | other _ writes ih =>
    rcases writes with zero|same
    · rw [zero]; decide
    rwa [same]
  | tile _ seen ih =>
    rcases seen with same|value
    · rwa [same]
    exact value
  | @absolute n i w hi k a b prev read mode index internal address entry exit update ih =>
    by_cases hit : 0x68d = a
    · rw [write,ite_eq_left hit]
      rw [← hit] at update
      rcases shift code read mode index internal (hit.trans address).symm entry exit with l|r
      · rw [update.1 l]; exact (shifts _ ih).1
      rw [update.2 r]; exact (shifts _ ih).2
    simpa [write,hit] using ih

theorem Trace.noRefill (code : Code ps) (trace : Trace ps m n)
    (layout : Draw.Layout rom) (before : Draw.HistoryTo rom 11 m)
    (after : Draw.HistoryTo rom 11 n) : NoRefill m n := by
  have tile {t : RAM} (h : Draw.HistoryTo rom 11 t) : t 0x68d = 0 ∨ t 0x68d = 0x54 :=
    h.cell layout (i := 11) (v := 84) (by decide) (by decide) rfl
  rcases tile before with empty|old
  · have h := trace.pattern code (by rw [empty]; decide)
    rcases tile after with gap|floor
    · exact .inl gap
    rw [floor] at h
    contradiction
  exact (tile after).imp_right fun solid ↦ solid.trans old.symm

end Speedrun.Warps.Skid.PadMotion.Sites.FloorFlow
#print axioms Speedrun.Warps.Skid.PadMotion.Sites.FloorFlow.shift
#print axioms Speedrun.Warps.Skid.PadMotion.Sites.FloorFlow.Trace.noRefill
