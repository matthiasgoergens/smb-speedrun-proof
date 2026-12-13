import Speedrun.Spring
import Speedrun.ModePath
import Speedrun.AirLanding

namespace Speedrun.Warps.Skid.GroundSnap
open Selector Background

/-- Project through the spring branch and the landing stores separately.
Other branches may go either way. Stop at external tails and before
the wall routine, whose RAM effects are checked separately. -/
def ends : List Nat := [0xdd32,0xdd47,0xde05,0xde0e,0xde2e,0xdf4b]

def flow (rom : ROM) (p : Nat) :=
  if ends.contains p then Flow.unknown else decode rom p

def edge (pcs : List Nat) (e : Event × Nat) :=
  pcs.contains e.2 && match e.1 with
    | .pass => true
    | .store a => decide (a%2048 ≠ 0x1d ∧ a%2048 ≠ 0xce ∧ a%2048 ≠ 0x9f ∧ a%2048 ≠ 0x433)
    | .call a => pcs.contains a
    | .transfer _ => false

def valid (rom : ROM) (pcs : List Nat) (p : Nat) :=
  match flow rom p with
    | .ret => true
    | .unknown => ends.contains p
    | .edges xs => xs.all (edge pcs)

def Code (rom : ROM) :=
  (∃ pcs : List Nat, 0xdd0a ∈ pcs ∧ 0xdd37 ∈ pcs ∧ 0xdee8 ∈ pcs ∧
    0xdd5e ∈ pcs ∧ pcs.all (valid rom pcs) = true) ∧
  (∀ (s : CPU) (x : Byte) (test : RAM → Bool),
    execute rom (.before 0xdd37) (fun u ↦ test u.ram) 3 0xdd32 s x [] =
      choose (inv (equal (s.ram 0x70e) 0)) false (test s.ram)) ∧
  ∀ (s : CPU) (x : Byte) (test : Byte → Byte → Byte → Byte → Bool),
    execute rom (.before 0xdd5e) (fun u ↦ test (u.ram 0xce) (u.ram 0x1d) (u.ram 0x9f) (u.ram 0x433))
      8 0xdd50 s x [] = test (s.ram 0xce) 0 0 0

/-- Store values are free except at the snap. At the landing we
carry the masked Y through the pipe helper, then project the mode
written at $DD5C. The helper may itself call other routines. -/
inductive Path (rom : ROM) : Nat → RAM → RAM → Prop where
  | done : Path rom p m m
  | pass : flow rom p = .edges xs → (.pass,q) ∈ xs →
      Path rom q m n → Path rom p m n
  | store : flow rom p = .edges xs → (.store a,q) ∈ xs →
      Path rom q (write m (a%2048) b) n → Path rom p m n
  | call : flow rom p = .edges xs → (.call a,q) ∈ xs →
      Path rom a m t → Path rom q t n → Path rom p m n
  | dry (s : CPU) (x : Byte) : (∀ test : RAM → Bool,
      execute rom (.before 0xdd37) (fun u ↦ test u.ram) 3 0xdd32 s x [] = test m) →
      Path rom 0xdd37 m n → Path rom 0xdd32 s.ram n
  | snap (s t : CPU) (x : Byte) :
      execute rom (.call 0xdd4d 0xdee8) (fun u ↦ u.ram 0xce == m 0xce)
        4 0xdd47 s x [] = true →
      Path rom 0xdee8 m t.ram →
      execute rom (.before 0xdd5e) (fun u ↦ u.ram 0xce == z 0xce && (u.ram 0x1d == z 0x1d &&
        (u.ram 0x9f == z 0x9f && u.ram 0x433 == z 0x433)))
        8 0xdd50 t x [] = true →
      Path rom 0xdd5e z n → Path rom 0xdd47 s.ram n
  | wall (s : CPU) : check rom (fun u ↦ u 0x1d == n 0x1d && (u 0xce == n 0xce &&
      (u 0x9f == n 0x9f && u 0x433 == n 0x433)))
      36 0xdf4b s = true → Path rom 0xdf4b s.ram n

/-- Derive the ordinary landing branch from the preceding movement.
No assumption about Y or about the spring flag at $DD32 is needed. -/
theorem Path.fromMove (code : Code rom) (s : CPU) (x : Byte)
    (approach : Spring.Approach rom s.ram) (tail : Path rom 0xdd37 s.ram n) :
    Path rom 0xdd32 s.ram n := by
  apply Path.dry s x _ tail
  intro test
  rw [code.2.1 s x test,approach.clear]
  simp [choose,inv,equal]

def Aligned (m : RAM) := (m 0xce).toNat % 16 = 0

def Settled (m : RAM) := Aligned m ∧ m 0x9f = 0 ∧ m 0x433 = 0

/-- A pre-existing alignment survives any helper. A change from
air to ground clears vertical speed and establishes alignment even if Y started unaligned. -/
theorem Path.keep (code : Code rom) (snap : SnapCode rom) (wall : ImpedeBlock rom)
    (path : Path rom 0xdd0a m n) (moving : m 0x1d ≠ 0) (ground : n 0x1d = 0) :
    Settled n := by
  obtain ⟨⟨pcs,entry,after,pipe,side,cert⟩,gate,clear⟩ := code
  have next {p xs e q} (mem : p ∈ pcs) (d : flow rom p = .edges xs)
      (step : (e,q) ∈ xs) : edge pcs (e,q) = true := by
    have h := List.all_eq_true.mp cert p mem
    simp only [valid,d,List.all_eq_true] at h
    exact h _ step
  suffices ∀ p u z, Path rom p u z → p ∈ pcs →
      Settled z ∨ (u 0x1d = z 0x1d ∧ u 0xce = z 0xce ∧
        u 0x9f = z 0x9f ∧ u 0x433 = z 0x433) by
    rcases this _ _ _ path entry with ok | same
    · exact ok
    exact (moving (same.1.trans ground)).elim
  intro p u z run
  induction run with
  | done => exact fun _ ↦ .inr ⟨rfl,rfl,rfl,rfl⟩
  | pass d e _ ih =>
    intro mem
    have h := next mem d e
    simp [edge] at h
    exact ih h
  | store d e _ ih =>
    intro mem
    have h := next mem d e
    simp [edge] at h
    simpa only [write,ite_eq_right (Ne.symm h.2.1),ite_eq_right (Ne.symm h.2.2.1),
      ite_eq_right (Ne.symm h.2.2.2.1),ite_eq_right (Ne.symm h.2.2.2.2)] using ih h.1
  | call d e _ _ body tail =>
    intro mem
    have h := next mem d e
    simp [edge] at h
    rcases tail h.1 with result | ⟨mode,y,v,f⟩
    · exact .inl result
    rcases body h.2 with yes | ⟨before,pos,vel,frac⟩
    · exact .inl (by simpa only [Settled,Aligned,← y,← v,← f] using yes)
    exact .inr ⟨before.trans mode,pos.trans y,vel.trans v,frac.trans f⟩
  | @dry a n s x seen _ ih =>
    intro _
    have same : s.ram = a := by
      funext j
      have test := seen (fun m ↦ m j == a j)
      rw [gate s x (fun m ↦ m j == a j)] at test
      simp [choose] at test
      exact test.2
    rw [same]
    exact ih after
  | @snap a z n s t x height _ mode _ body tail =>
    intro _
    rw [snap.2.1 s x (fun y ↦ y == a 0xce),beq_iff_eq] at height
    rw [clear t x (fun y state v f ↦ y == z 0xce && (state == z 0x1d &&
      (v == z 0x9f && f == z 0x433)))] at mode
    simp only [Bool.and_eq_true,beq_iff_eq] at mode
    have maskZero : ∀ b : Byte, (mask 0xf0 b).toNat % 16 = 0 := by decide +kernel
    have aligned : Aligned t.ram := by
      rcases body pipe with yes | ⟨_,y,_,_⟩
      · exact yes.1
      unfold Aligned
      rw [← y,← height]
      exact maskZero _
    left
    rcases tail side with yes | ⟨_,y,v,f⟩
    · exact yes
    refine ⟨?_,(mode.2.2.1.trans v).symm,(mode.2.2.2.trans f).symm⟩
    unfold Aligned
    rw [← y,← mode.1]
    exact aligned
  | wall s seen =>
    intro _
    right
    rw [wall] at seen
    simp only [choose] at seen
    repeat' split at seen
    all_goals exact (by simpa [blockSide,push,write] using seen)

end Speedrun.Warps.Skid.GroundSnap
#print axioms Speedrun.Warps.Skid.GroundSnap.Path.keep
