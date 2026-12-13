import Speedrun.GapWrites

namespace Speedrun.Warps.Skid.Spring
open Selector TimerWrites

def sites : List Nat := [0xb8ff,0xb91a,0xded9]

def review (pc w : Nat) :=
  match Gap.direct w with
  | none => true
  | some a => a ≥ 8192 || a%2048 != 0x70e || sites.contains pc

abbrev Audit (ps : List Nat) := auditPages review 0x8000 ps = true

/-- The interval starts at horizontal movement and ends before the foot
routine can start a spring. Allow any zero-page and stack traffic. -/
inductive Store (ps : List Nat) : Nat → Prop where
  | fixed : Gap.fetched ps i w → Gap.direct w = some a → a < 8192 →
      0x8000+i ∉ sites → Store ps (a%2048)
  | low : a < 0x200 → Store ps a
  | indexed : Gap.fetched ps i w → width (w%256) = some 255 →
      (w/256+k < 0x70e ∨ (0x70e < w/256 ∧ w/256+k < 0x800)) →
      Store ps ((w/256+k)%65536%2048)
  | buffer : Gap.fetched ps i w → w%256 ∈ [0x81,0x91] →
      0x500 ≤ a → a < 0x6a0 → Store ps a

theorem Store.away (audit : Audit ps) (store : Store ps a) : a ≠ 0x70e := by
  cases store with
  | fixed read dst ram outside =>
    have h := verified audit read.2
    simpa [review,dst,show ¬ 8192 ≤ _ from Nat.not_le.mpr ram,outside] using h
  | low | indexed | buffer => omega

inductive Writes (ps : List Nat) : RAM → RAM → Prop where
  | start : Writes ps m m
  | next : Writes ps m n → Store ps a → Writes ps m (write n a b)

theorem Writes.keep (audit : Audit ps) (trace : Writes ps m n) : n 0x70e = m 0x70e := by
  induction trace with
  | start => rfl
  | next _ store ih => simpa [write,(store.away audit).symm] using ih

def entry (rom : ROM) (s : CPU) (x : Byte) :=
  execute rom (.before 0xbf0e) (fun _ ↦ true) 3 0xbf09 s x []

def Code (rom : ROM) :=
  ∀ s x, entry rom s x = choose (inv (equal (s.ram 0x70e) 0)) false true

/-- Observe the ordinary horizontal branch, including zero displacement.
The store trace covers the entire interval from $BF09 to $DD32. -/
def Approach (rom : ROM) (m : RAM) :=
  Code rom ∧ ∃ (ps : List Nat) (s : CPU) (x : Byte),
    Audit ps ∧ entry rom s x = true ∧ Writes ps s.ram m

theorem Approach.clear (path : Approach rom m) : m 0x70e = 0 := by
  obtain ⟨code,ps,s,x,audit,seen,trace⟩ := path
  rw [trace.keep audit]
  rw [code] at seen
  simpa [choose,inv,equal] using seen

end Speedrun.Warps.Skid.Spring
#print axioms Speedrun.Warps.Skid.Spring.Approach.clear
