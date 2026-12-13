import Speedrun.ReleaseMode
import Speedrun.IndexCap

namespace Speedrun.Warps.Skid.ModePath
open Selector Background

/-- Block bumps use the register trace and the ordinary two-slot invariant.
The other helpers only need matched calls and returns. -/
def Call (rom : ROM) (a : Nat) (m n : RAM) :=
  if a = 0xbced then Index.Slot m ∧ ∃ s t, Index.Run rom a m s n t
  else BlockWrites.Trace rom a m n

/-- Stop at the second return, coin pickup or side exit. -/
def ends := [0xdd0a,0xdd1a,0xdd5e]

def flow (rom : ROM) (p : Nat) :=
  if ends.contains p then Flow.ret else decode rom p

inductive Path (rom : ROM) : Nat → RAM → Nat → RAM → Prop where
  | done : Path rom p m p m
  | pass : flow rom p = .edges xs → (.pass,q) ∈ xs →
      Path rom q m r z → Path rom p m r z
  | store : flow rom p = .edges xs → (.store a,q) ∈ xs →
      Path rom q (write m (a%2048) b) r z → Path rom p m r z
  | call : flow rom p = .edges xs → (.call a,q) ∈ xs →
      Call rom a m n → Path rom q n r z → Path rom p m r z

def edge (pcs subs : List Nat) (e : Event × Nat) :=
  pcs.contains e.2 && match e.1 with
    | .pass => true
    | .store a => decide (a%2048 ≠ 0x1d)
    | .call a => subs.contains a
    | .transfer _ => false

def valid (rom : ROM) (pcs subs : List Nat) (p : Nat) :=
  match flow rom p with
    | .ret => true
    | .edges xs => xs.all (edge pcs subs)
    | .unknown => false

def Code (rom : ROM) :=
  ∃ bg hs blocks pcs subs : List Nat, Index.Code rom bg hs blocks ∧
    (Head.destinations.all subs.contains &&
      subs.all (fun p ↦ BlockWrites.valid rom subs p [0x1d])) = true ∧
    0xdc86 ∈ pcs ∧ 0xdcf6 ∈ pcs ∧ pcs.all (valid rom pcs subs) = true

theorem Call.trace (code : Index.Code rom bg hs blocks) (call : Call rom a m n) :
    BlockWrites.Trace rom a m n := by
  unfold Call at call
  split at call
  · subst a
    obtain ⟨slot,s,t,run⟩ := call
    have mem := code.blocks
    simp only [BlockWrites.checked,Bool.and_eq_true,List.contains_iff_mem] at mem
    have start : Index.Fits (Index.pre 0xbced false) m s := by
      change Index.Fits {} m s
      refine ⟨?_,trivial,?_,?_,slot⟩ <;> simp <;> omega
    exact (Index.project code.blocks code.index code.jump run mem.1.1.1 false rfl start).1
  exact call


theorem Path.keep (code : Code rom) (path : Path rom p m r z)
    (entry : p = 0xdc86 ∨ p = 0xdcf6) : m 0x1d = z 0x1d := by
  obtain ⟨bg,hs,blocks,pcs,subs,index,cert,first,second,ok⟩ := code
  have start : p ∈ pcs := by rcases entry with rfl|rfl <;> assumption
  clear entry
  have next {p xs e q} (mem : p ∈ pcs) (d : flow rom p = .edges xs)
      (step : (e,q) ∈ xs) : edge pcs subs (e,q) = true := by
    have h := List.all_eq_true.mp ok p mem
    simp only [valid,d,List.all_eq_true] at h
    exact h _ step
  induction path with
  | done => rfl
  | pass d step _ ih =>
    have h := next start d step
    simp [edge] at h
    exact ih h
  | store d step _ ih =>
    have h := next start d step
    simp [edge] at h
    exact Eq.trans (by simp [write,Ne.symm h.2]) (ih h.1)
  | call d step call _ ih =>
    have h := next start d step
    simp [edge] at h
    exact (BlockWrites.preservesOn cert index.jump (call.trace index) h.2 0x1d
      (by simp)).trans (ih h.1)

def Entry (rom : ROM) (start footCPU : CPU) (m : RAM) :=
  ∃ n, (∀ test, run rom (.before 0xdc86) test 12 0xdc73 start = test n) ∧
    Path rom 0xdc86 n 0xdcf6 footCPU.ram ∧ Path rom 0xdcf6 footCPU.ram 0xdd0a m

theorem Entry.moving (mode : ModeCode rom) (code : Code rom)
    (path : Entry rom start footCPU m) : m 0x1d ≠ 0 := by
  obtain ⟨n,run,front,feet⟩ := path
  rw [← feet.keep code (.inr rfl),← front.keep code (.inl rfl)]
  apply modeEntry.moving (s := start) mode
  unfold modeEntry
  rw [run]
  simp

end Speedrun.Warps.Skid.ModePath
#print axioms Speedrun.Warps.Skid.ModePath.Entry.moving
