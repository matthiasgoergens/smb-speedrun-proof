import Speedrun.IndexPipe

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

theorem HeadTrace.cell (code : ProbeCode rom) (blocks : HeadCode rom)
    (trace : HeadTrace rom m n) (i : Nat) (field : i ∈ BlockWrites.fields)
    (protectedCell : quiet (.store i) = false) : m i = n i := by
  obtain ⟨pcs,subs,cert,start,_,calls⟩ := code
  obtain ⟨dispatch,bs,checked⟩ := blocks
  obtain ⟨es,tail,path,effects⟩ := trace
  have ok : ∀ e ∈ es, quiet e = true := fun e h ↦
    prefixQuiet (safeFrom cert start path) e (List.mem_append_left _ h)
  clear path
  induction effects with
  | done => rfl
  | @step m n e es z step _ ih =>
    have allowed := ok e (by simp)
    have keep := ih (fun a h ↦ ok a (List.mem_cons_of_mem _ h))
    rw [← keep]
    cases e with
    | pass =>
      change n = m at step
      subst n
      rfl
    | transfer => contradiction
    | store a =>
      obtain ⟨b,rfl⟩ := step
      have ne : i ≠ a%2048 := by
        intro eq
        rw [eq] at protectedCell
        simp [quiet] at protectedCell allowed
        grind
      simp [write,ne]
    | call a =>
      have ne : a ≠ 0xdf4b := by intro eq; subst a; revert allowed; decide
      simp only [effect,ne,↓reduceIte,withHead] at step
      split at step
      · have mem : 0xbced ∈ bs := by
          simp only [BlockWrites.checked,Bool.and_eq_true,List.contains_iff_mem] at checked
          exact checked.1.1.1
        have eq := BlockWrites.preserves_cell checked dispatch step mem
        exact eq i field
      rename_i other
      simp only [quiet,List.contains_iff_mem,List.mem_cons] at allowed
      have mem := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp calls).1 a
        (allowed.resolve_left other)
      have eq := preserves_cell calls step (List.contains_iff_mem.mp mem)
      exact eq i protectedCell

theorem HeadTrace.keep (code : ProbeCode rom) (blocks : HeadCode rom)
    (trace : HeadTrace rom m n) : m 0x45 = n 0x45 ∧ m 0x57 = n 0x57 :=
  ⟨trace.cell code blocks _ (by decide) rfl,trace.cell code blocks _ (by decide) rfl⟩

/-- From BDA2 to BDB1 the last zero-page store can overwrite
vertical speed only at X = 247. In that case a preceding store
has already cleared horizontal speed. -/
def bumpStore (rom : ROM) (s : CPU) (x : Byte) (addr : Nat) (test : Byte → Bool) :=
  execute rom (.before 0xbdb1) (fun t ↦ test (t.ram addr)) 8 0xbda2 s x []

def resumeFeet (rom : ROM) (s : CPU) (addr : Nat) (test : Byte → Bool) :=
  execute rom (.before 0xdcf6) (fun t ↦ test (t.ram addr)) 2 0xdce7 s 0 []

structure BumpCode (rom : ROM) : Prop where
  setup : Setup.Code rom
  index : ∃ bg hs pcs, Index.Code rom bg hs pcs
  reset : ∀ s x test, bumpStore rom s x 0x9f test =
    test (if 0x9f = (0xa8 + x.toNat) % 256 then 254 else 0)
  wrap : ∀ s test, bumpStore rom s 247 0x57 test = test 0
  resume : ∀ s addr test, resumeFeet rom s addr test = test (s.ram addr)
  returns : ∃ pcs : List Nat, 0xbdb1 ∈ pcs ∧ 0xbd7b ∈ pcs ∧
    (Head.destinations.all pcs.contains &&
      pcs.all (fun p ↦ BlockWrites.valid rom pcs p [0x9f,0x57])) = true

/-- Link the projected byte through the two instruction fragments.
The intervening item dispatch and block returns are traced separately. -/
def BumpByte (rom : ROM) (s t : CPU) (x : Byte) (a m : RAM) (addr : Nat) :=
  (∀ test, bumpStore rom s x addr test = test (a addr)) ∧
  ∀ test, resumeFeet rom t addr test = test (m addr)

/-- Either track the register from the page clear or record the
horizontal speed byte as well, allowing any register at BDA2. -/
def BumpTrace (rom : ROM) (m : RAM) :=
  ∃ (s t : CPU) (x : Byte) (a b : RAM),
    (Index.BumpEntry rom s.ram x ∨ BumpByte rom s t x a m 0x57) ∧
    BumpByte rom s t x a m 0x9f ∧
    BlockWrites.Trace rom 0xbdb1 a b ∧ BlockWrites.Trace rom 0xbd7b b t.ram

theorem BumpTrace.stopped (code : BumpCode rom) (dispatch : Head.SafeDispatch rom)
    (trace : BumpTrace rom m) : m 0x9f = 0 ∨ m 0x57 = 0 := by
  obtain ⟨pcs,start,ret,checked⟩ := code.returns
  obtain ⟨s,t,x,a,b,entry,vertical,items,finish⟩ := trace
  have keep (i : Nat) (field : i ∈ [0x9f,0x57]) (seen : BumpByte rom s t x a m i)
      (reset : ∀ test, bumpStore rom s x i test = test 0) : m i = 0 := by
    have h := seen.1 (fun v ↦ decide (v = 0))
    rw [reset] at h
    have first : a i = 0 := of_decide_eq_true h.symm
    have mid := BlockWrites.preservesOn checked dispatch items start i field
    have endEq := BlockWrites.preservesOn checked dispatch finish ret i field
    have out := seen.2 (fun v ↦ decide (v = 0))
    rw [code.resume,← endEq,← mid,first] at out
    exact of_decide_eq_true out.symm
  by_cases wrap : x = 247
  · subst x
    rcases entry with history | horizontal
    · obtain ⟨_,_,_,index⟩ := code.index
      have := history.slot code.setup index
      exact False.elim ((by decide : ¬ ((247 : Byte) = 0 ∨ (247 : Byte) = 1)) this)
    · exact .inr (keep _ (by decide) horizontal (code.wrap s))
  · left
    apply keep 0x9f (by decide) vertical
    intro test
    have miss : 0x9f ≠ (0xa8 + x.toNat) % 256 := by
      rw [← BitVec.toNat_inj] at wrap
      change x.toNat ≠ 247 at wrap
      omega
    rw [code.reset,ite_eq_right miss]

end Speedrun.Selector.Background
#print axioms Speedrun.Selector.Background.BumpTrace.stopped
#print axioms Speedrun.Selector.Background.HeadTrace.keep
#print axioms Speedrun.Selector.Background.ProbeTrace.keep
