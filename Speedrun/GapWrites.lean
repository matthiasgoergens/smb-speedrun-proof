import Speedrun.TimerWrites
import Speedrun.AirPad

namespace Speedrun.Warps.Skid.Gap
open Selector TimerWrites

def cells : List Nat := [0x1d,0x9f,0xce,0x416,0x433,0x704,0x70a]

/-- Candidate direct writes, including overlapping decodes in data.
This is an exclusion premise on a gap, not a reachability result. -/
def directSites : List Nat :=
  [0x8385,0x9020,0x9138,0x9143,0x9153,0x916d,0x919e,0x9d7c,
   0xb0bf,0xb1d8,0xb203,0xb3d6,0xb3e4,0xb468,0xb470,0xb4a7,
   0xb4aa,0xb4b9,0xb4ed,0xb4f3,0xb4f9,0xb50c,0xb8ce,0xb8d0,
   0xb8d5,0xb8d7,0xb8fb,0xbda9,0xbe11,0xd94a,0xd95f,0xd9b0,
   0xd9f3,0xdbcd,0xdbf2,0xdc32,0xdc3b,0xdc3d,0xdc84,0xdcf4,
   0xdd4b,0xdd52,0xdd54,0xdd5c,0xde8a,0xfddb]

def direct (w : Nat) : Option Nat :=
  match w%256 with
  | 0x84 | 0x85 | 0x86 | 0x06 | 0x26 | 0x46 | 0x66 | 0xc6 | 0xe6 => some (w/256%256)
  | 0x8c | 0x8d | 0x8e | 0x0e | 0x2e | 0x4e | 0x6e | 0xce | 0xee => some (w/256)
  | _ => none

def review (pc w : Nat) :=
  match direct w with
  | none => true
  | some a => a ≥ 8192 || !cells.contains (a%2048) || directSites.contains pc

abbrev Audit (ps : List Nat) := auditPages review 0x8000 ps = true

/-- Byte offsets for non-player object arrays. Allow small slots
in arrays sharing player slot zero, but exclude that slot. -/
def object (b k : Nat) : Prop :=
  ((b = 0xf ∨ b = 0x16) ∧ k ≤ 6) ∨
  (0x1e ≤ b ∧ b ≤ 0x88 ∨ 0x9f ≤ b ∧ b ≤ 0xb6 ∨ 0xce ≤ b ∧ b ≤ 0xe9) ∧
  k ≤ 21 ∧ (b = 0x9f ∨ b = 0xce → 0 < k)

def indexed (b k : Nat) : Prop :=
  (0x100 ≤ b ∧ b ≤ 0x301 ∧ k ≤ 255) ∨
  (0x302 ≤ b ∧ b < 0x380 ∧ k < 128) ∨
  (0x380 ≤ b ∧ b ≤ 0x400 ∧ k ≤ 21) ∨
  ((b = 0x416 ∨ b = 0x433) ∧ 1 ≤ k ∧ k ≤ 21) ∨
  (0x434 ≤ b ∧ b < 0x600 ∧ k ≤ 255) ∨
  (0x600 ≤ b ∧ b < 0x680 ∧ k < 128) ∨
  (0x680 ≤ b ∧ b ≤ 0x6e4 ∧ k < 32) ∨
  (0x6f1 ≤ b ∧ b ≤ 0x6f3 ∧ k < 16) ∨
  (b = 0x6fc ∧ k ≤ 1) ∨
  (0x70b ≤ b ∧ b ≤ 0x7d7 ∧ k < 64)

/-- Require the full decode window inside the cartridge. -/
def fetched (ps : List Nat) (i w : Nat) := i ≤ 0x7ffd ∧ fetch ps i = some w

/-- Project internal RAM writes only. The caller supplies the
effective indirect destination, and the actual byte index for
each indexed instruction. Stack traffic stays in page one. -/
inductive Store (ps : List Nat) : Nat → Prop where
  | fixed : fetched ps i w → direct w = some a → a < 8192 →
      0x8000+i ∉ directSites → Store ps (a%2048)
  | zp : fetched ps i w →
      w%256 ∈ [0x94,0x95,0x96,0x16,0x36,0x56,0x76,0xd6,0xf6] →
      object (w/256%256) k → Store ps ((w/256%256+k)%256)
  | array : fetched ps i w → width (w%256) = some 255 →
      indexed (w/256) k → Store ps ((w/256+k)%65536%2048)
  | buffer : fetched ps i w → w%256 ∈ [0x81,0x91] →
      0x500 ≤ a → a < 0x6a0 → Store ps a
  | stack : 0x100 ≤ a → a < 0x200 → Store ps a

theorem Store.away (code : Audit ps) (store : Store ps a) : a ∉ cells := by
  cases store with
  | fixed read dst ram outside =>
    have h := verified code read.2
    simpa [review,dst,show ¬ 8192 ≤ _ from Nat.not_le.mpr ram,outside] using h
  | zp _ _ bounds =>
    simp [cells]
    unfold object at bounds
    omega
  | array _ _ bounds =>
    simp [cells]
    unfold indexed at bounds
    omega
  | buffer | stack => simp [cells]; omega

inductive Writes (ps : List Nat) : RAM → RAM → Prop where
  | start : Writes ps m m
  | next : Writes ps m n → Store ps a → Writes ps m (write n a b)

theorem Writes.keep (code : Audit ps) (trace : Writes ps m n) :
    ∀ a ∈ cells, m a = n a := by
  induction trace with
  | start => intros; rfl
  | @next n a b _ store ih =>
    intro j hj
    have ne : j ≠ a := fun eq ↦ store.away code (eq ▸ hj)
    simp [write,ne,ih j hj]

#print axioms Writes.keep
/-- The caller gives the wall-return state, every intervening
internal RAM write and a pad path from the resulting RAM. -/
def Step (ps : List Nat) (rom : ROM) (y v z w : Int) (g : Nat) :=
  ∃ (m : RAM) (s : CPU) (slot : Bool), packedY m = y ∧ verticalSpeed m = v ∧
    (m 0x70a).toNat = g ∧ m 0x704 = 0 ∧ m 0x1d = (if slot then 2 else 1) ∧
    Writes ps m s.ram ∧ Air.PadFrom rom s z w

theorem atPad {s : CPU} {slot : Bool} {m : RAM} (audit : Audit ps) (writes : Writes ps m s.ram)
    (dry : m 0x704 = 0) (state : m 0x1d = (if slot then 2 else 1)) :
    Air.airborne s slot = s := by
  have eq := writes.keep audit
  have land := (eq 0x704 (by decide)).symm.trans dry
  have slotEq := (eq 0x1d (by decide)).symm.trans state
  unfold Air.airborne CPU.store
  congr 1
  funext i
  grind

theorem Step.pad (audit : Audit ps) (path : Step ps rom y v z w g) :
    Air.PadStep rom y v z w g := by
  obtain ⟨m,s,slot,rfl,rfl,rfl,dry,state,writes,run⟩ := path
  have eq := writes.keep audit
  exact ⟨s,slot,by simp only [packedY,eq 0xce (by decide),eq 0x416 (by decide)],
    by simp only [verticalSpeed,eq 0x9f (by decide),eq 0x433 (by decide)],
    congrArg BitVec.toNat (eq 0x70a (by decide)).symm,by rwa [atPad audit writes dry state]⟩

theorem contacts (audit : Audit ps) (path : ContactSeries rom x a (Step ps rom)) :
    ContactSeries rom x a (Air.PadStep rom) := by
  obtain ⟨y,v,z,w,g,source,paths,calls⟩ := path
  exact ⟨y,v,z,w,g,source,paths,fun k h ↦ (calls k h).pad audit⟩

#print axioms atPad
#print axioms contacts
end Speedrun.Warps.Skid.Gap
