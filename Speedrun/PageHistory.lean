import Speedrun.GapWrites

namespace Speedrun.Warps.Skid.PageHistory
open Selector TimerWrites

def sites : List Nat :=
  [0x8502,0x851c,0x913f,0xb3ea,0xbf41,0xcfca,0xcffe,0xd0e9,0xd2b6,0xd709,
   0xd79a,0xd7e8,0xd968,0xdb58,0xdc37,0xdfd1,0xe008,0xe688,0xe68e,0xed0b]

def review (pc w : Nat) :=
  match Gap.direct w with
  | none => true
  | some a => a ≥ 8192 || a%2048 != 0xb5 || sites.contains pc

abbrev Audit (ps : List Nat) := auditPages review 0x8000 ps = true

def object (b k : Nat) : Prop :=
  (b ≤ 0x9f ∧ k ≤ 21) ∨ (b ≤ 0xa8 ∧ k ≤ 12) ∨
  (0xb5 ≤ b ∧ b ≤ 0xe9 ∧ k ≤ 21 ∧ (b = 0xb5 → 0 < k))

def array (b k : Nat) : Prop := 0x100 ≤ b ∧ b + k < 0x800

/-- Internal writes from one successful collision gate to the next
gravity call. This interval includes horizontal movement. -/
inductive Store (ps : List Nat) : Nat → Prop where
  | fixed : Gap.fetched ps i w → Gap.direct w = some a → a < 8192 →
      0x8000+i ∉ sites → Store ps (a%2048)
  | zp : Gap.fetched ps i w →
      w%256 ∈ [0x94,0x95,0x96,0x16,0x36,0x56,0x76,0xd6,0xf6] →
      object (w/256%256) k → Store ps ((w/256%256+k)%256)
  | indexed : Gap.fetched ps i w → width (w%256) = some 255 →
      array (w/256) k → Store ps ((w/256+k)%65536%2048)
  | buffer : Gap.fetched ps i w → w%256 ∈ [0x81,0x91] →
      0x500 ≤ a → a < 0x6a0 → Store ps a
  | stack : 0x100 ≤ a → a < 0x200 → Store ps a

theorem Store.away (audit : Audit ps) (store : Store ps a) : a ≠ 0xb5 := by
  cases store with
  | fixed read dst ram outside =>
    have h := verified audit read.2
    simpa [review,dst,show ¬ 8192 ≤ _ from Nat.not_le.mpr ram,outside] using h
  | zp _ _ bounds => unfold object at bounds; omega
  | indexed _ _ bounds => unfold array at bounds; omega
  | buffer | stack => omega

inductive Writes (ps : List Nat) : RAM → RAM → Prop where
  | start : Writes ps m m
  | next : Writes ps m n → Store ps a → Writes ps m (write n a b)

theorem Writes.keep (audit : Audit ps) (trace : Writes ps m n) : n 0xb5 = m 0xb5 := by
  induction trace with
  | start => rfl
  | next _ store ih => simpa [write,(store.away audit).symm] using ih

theorem nextPage (audit : Audit ps) (code : PageGate.Code rom)
    (passed : PageGate.gate rom t = true) (trace : Writes ps t.ram m) : m 0xb5 = 1 := by
  rw [trace.keep audit]
  rw [code.guard] at passed
  simpa [choose,inv,equal] using passed

/-- Use the previous gate and inter-frame stores for the input
page, then the post-movement prefix for the output page. -/
theorem linkedStep (audit : Audit ps) (code : PageGate.Code rom)
    (transit : ToFeet.Code rom) (prev s t : CPU) (m : RAM)
    (passed : PageGate.gate rom prev = true) (trace : Writes ps prev.ram s.ram)
    (position : PageGate.pageCall rom s (fun p ↦ p == m 0xb5) = true)
    (motion : gravityCall rom s (fun p f u r ↦ decide
      (256*p.toNat + (f.toNat : Int) = packedY m ∧
       256*NES.signedByte u.toFin + (r.toNat : Int) = verticalSpeed m)) = true)
    (path : ToFeet.Path rom 0xb12e m t.ram)
    (down : 0 ≤ verticalSpeed m) (hit : PageGate.gate rom t = true) :
    PageGate.Step rom (packedY s.ram) (verticalSpeed s.ram)
      (packedY m) (verticalSpeed m) (s.ram 0x709).toNat := by
  have page := nextPage audit code passed trace
  exact ToFeet.pageStep transit s t m (by rw [page]; decide) position motion path down hit

#print axioms linkedStep
#print axioms nextPage
end Speedrun.Warps.Skid.PageHistory
