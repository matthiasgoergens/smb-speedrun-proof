import Speedrun.BlockWrites

namespace Speedrun.Selector.Background

/-- Trace from the head or foot probe to the jump to ImpedePlayerMove.
The used block path avoids the block-object subroutine. All calls
in the prefix must return normally. -/
def ProbeTrace (rom : ROM) (m n : RAM) (pc : Nat := 0xdcc1) :=
  ∃ es, Path rom pc (es ++ [.transfer 0xdf4b]) ∧
    Effects rom (withHead rom (fun _ _ ↦ False)) es m n

def ProbeCode (rom : ROM) :=
  ∃ pcs subs, certificate rom pcs = true ∧ 0xdcc1 ∈ pcs ∧ 0xdcf6 ∈ pcs ∧ coverage rom subs = true

private theorem prefixQuiet (ok : Safe (es ++ [.transfer 0xdf4b])) :
    ∀ e ∈ es, quiet e = true := by
  induction es with
  | nil => simp
  | cons a es ih =>
    simp only [List.cons_append] at ok
    generalize htail : es ++ [.transfer 0xdf4b] = rest at ok
    cases ok with
    | helper h tail =>
      subst rest
      intro e mem
      rcases List.mem_cons.mp mem with rfl | inTail
      · exact h
      · exact ih tail e inTail
    | _ => simp_all

theorem ProbeTrace.keep (code : ProbeCode rom) (trace : ProbeTrace rom m n pc)
    (entry : pc = 0xdcc1 ∨ pc = 0xdcf6) :
    coord m = coord n ∧ velocity m = velocity n := by
  obtain ⟨pcs,subs,cert,head,feet,calls⟩ := code
  have start : pc ∈ pcs := by rcases entry with rfl|rfl <;> assumption
  obtain ⟨es,path,effects⟩ := trace
  have ok := prefixQuiet (safeFrom cert start path)
  clear path
  induction effects with
  | done => exact ⟨rfl,rfl⟩
  | @step m n e es z step _ ih =>
    have allowed := ok e (by simp)
    obtain ⟨pos,vel⟩ := ih (fun a h ↦ ok a (List.mem_cons_of_mem _ h))
    rw [← pos,← vel]
    cases e with
    | pass =>
      change n = m at step
      subst n
      exact ⟨rfl,rfl⟩
    | transfer => contradiction
    | store a =>
      obtain ⟨b,rfl⟩ := step
      simp [quiet] at allowed
      simp [coord,position,velocity,write] <;> grind
    | call a =>
      have ne : a ≠ 0xdf4b := by intro eq; subst a; revert allowed; decide
      simp only [effect,ne,↓reduceIte,withHead] at step
      split at step
      · contradiction
      rename_i other
      simp only [quiet,List.contains_iff_mem,List.mem_cons] at allowed
      have mem := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp calls).1 a
        (allowed.resolve_left other)
      have eq := preserves_cell calls step (List.contains_iff_mem.mp mem)
      simp only [coord,position,velocity,eq 0x6d rfl,eq 0x86 rfl,eq 0x400 rfl,
        eq 0x57 rfl,eq 0x705 rfl,and_self]

/-- Up to the foot check, allow the block-object handler as well
as the ordinary helpers. Keep a complete control path through the
wall transfer, but require memory events only for this prefix. -/
def HeadTrace (rom : ROM) (m n : RAM) :=
  ∃ es tail, Path rom 0xdcc1 ((es ++ tail) ++ [.transfer 0xdf4b]) ∧
    Effects rom (withHead rom (BlockWrites.Trace rom 0xbced)) es m n

def HeadCode (rom : ROM) :=
  Head.SafeDispatch rom ∧ ∃ pcs, BlockWrites.checked rom pcs = true

theorem HeadTrace.keep (code : ProbeCode rom) (blocks : HeadCode rom)
    (trace : HeadTrace rom m n) : m 0x45 = n 0x45 ∧ m 0x57 = n 0x57 := by
  obtain ⟨pcs,subs,cert,start,_,calls⟩ := code
  obtain ⟨dispatch,bs,checked⟩ := blocks
  obtain ⟨es,tail,path,effects⟩ := trace
  have ok : ∀ e ∈ es, quiet e = true := fun e h ↦
    prefixQuiet (safeFrom cert start path) e (List.mem_append_left _ h)
  clear path
  induction effects with
  | done => exact ⟨rfl,rfl⟩
  | @step m n e es z step _ ih =>
    have allowed := ok e (by simp)
    obtain ⟨dir,speed⟩ := ih (fun a h ↦ ok a (List.mem_cons_of_mem _ h))
    rw [← dir,← speed]
    cases e with
    | pass =>
      change n = m at step
      subst n
      exact ⟨rfl,rfl⟩
    | transfer => contradiction
    | store a =>
      obtain ⟨b,rfl⟩ := step
      simp [quiet] at allowed
      simp [write] <;> grind
    | call a =>
      have ne : a ≠ 0xdf4b := by intro eq; subst a; revert allowed; decide
      simp only [effect,ne,↓reduceIte,withHead] at step
      split at step
      · have mem : 0xbced ∈ bs := by
          simp only [BlockWrites.checked,Bool.and_eq_true,List.contains_iff_mem] at checked
          exact checked.1.1.1
        have eq := BlockWrites.preserves_cell checked dispatch step mem
        exact ⟨eq _ (by decide),eq _ (by decide)⟩
      rename_i other
      simp only [quiet,List.contains_iff_mem,List.mem_cons] at allowed
      have mem := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp calls).1 a
        (allowed.resolve_left other)
      have eq := preserves_cell calls step (List.contains_iff_mem.mp mem)
      exact ⟨eq _ rfl,eq _ rfl⟩

/-- After the block bump, the item dispatch can still call helpers
and use JumpEngine. Check every reachable store through both returns. -/
def BumpCode (rom : ROM) :=
  (∀ (s : CPU) (x : Byte) (test : Byte → Bool), x = 0 ∨ x = 1 →
    execute rom (.before 0xbdb1) (fun t ↦ test (t.ram 0x9f)) 8 0xbda2 s x [] = test 0) ∧
  (∀ (s : CPU) (test : Byte → Bool),
    execute rom (.before 0xdcf6) (fun t ↦ test (t.ram 0x9f)) 2 0xdce7 s 0 [] =
      test (s.ram 0x9f)) ∧
  ∃ pcs : List Nat, 0xbdb1 ∈ pcs ∧ 0xbd7b ∈ pcs ∧
    (Head.destinations.all pcs.contains &&
      pcs.all (fun p ↦ BlockWrites.valid rom pcs p [0x9f])) = true

def BumpTrace (rom : ROM) (m : RAM) :=
  ∃ (s t : CPU) (x : Byte) (a b : RAM),
    (x = 0 ∨ x = 1) ∧
    (∀ test : Byte → Bool, execute rom (.before 0xbdb1) (fun u ↦ test (u.ram 0x9f))
      8 0xbda2 s x [] = test (a 0x9f)) ∧
    BlockWrites.Trace rom 0xbdb1 a b ∧ BlockWrites.Trace rom 0xbd7b b t.ram ∧
    ∀ test : Byte → Bool, execute rom (.before 0xdcf6) (fun u ↦ test (u.ram 0x9f))
      2 0xdce7 t 0 [] = test (m 0x9f)

theorem BumpTrace.zero (code : BumpCode rom) (dispatch : Head.SafeDispatch rom)
    (trace : BumpTrace rom m) : m 0x9f = 0 := by
  obtain ⟨reset,resume,pcs,start,ret,checked⟩ := code
  obtain ⟨s,t,x,a,b,slot,init,items,finish,last⟩ := trace
  have h := init (fun v ↦ decide (v = 0))
  rw [reset s x (fun v ↦ decide (v = 0)) slot] at h
  have first : a 0x9f = 0 := of_decide_eq_true h.symm
  have mid := BlockWrites.preservesOn checked dispatch items start 0x9f (by decide)
  have endEq := BlockWrites.preservesOn checked dispatch finish ret 0x9f (by decide)
  have out := last (fun v ↦ decide (v = 0))
  rw [resume t (fun v ↦ decide (v = 0)),← endEq,← mid,first] at out
  exact of_decide_eq_true out.symm

end Speedrun.Selector.Background
#print axioms Speedrun.Selector.Background.BumpTrace.zero
#print axioms Speedrun.Selector.Background.HeadTrace.keep
#print axioms Speedrun.Selector.Background.ProbeTrace.keep
