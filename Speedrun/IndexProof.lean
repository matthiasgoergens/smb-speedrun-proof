import Speedrun.IndexTrace

namespace Speedrun.Selector.Index
open Background BlockWrites

private theorem follow (h : link p save b q = true)
    (start : Fits b m s)
    (ih : ∀ c, (!c || context q) = true → Fits (pre q c) m s →
      Trace r q m n ∧ Fits (post q c) n t) :
    Trace r q m n ∧ Fits (post p save) n t := by
  simp only [link,Bool.and_eq_true] at h
  have result := ih save h.1.1 (weaken start h.1.2)
  exact ⟨result.1,weaken result.2 h.2⟩

private theorem atPC {r : ROM} {pcs : List Nat}
    (index : Index.checked r pcs = true) {i : Nat} {c : Bool}
    (member : i ∈ pcs) (contextOK : (!c || context i) = true) :
    validAt r i c = true := by
  simp only [Index.checked,Bool.and_eq_true,List.all_eq_true] at index
  have good := index.2 i member
  unfold Index.valid at good
  cases c <;> simp_all

private theorem successor {r : ROM} {pcs : List Nat}
    (flow : BlockWrites.checked r pcs = true)
    (index : Index.checked r pcs = true) {i c xs e q} (member : i ∈ pcs)
    (contextOK : (!c || context i) = true)
    (dec : instruction r i = .edges xs) (edge : (e,q) ∈ xs) :
    q ∈ pcs ∧ edgeOK r i c (e,q) = true ∧ (∀ a, e = .call a → a ∈ pcs) := by
  simp only [BlockWrites.checked,Bool.and_eq_true,List.all_eq_true] at flow
  have good := flow.2 i member
  have ok := atPC index member contextOK
  simp only [BlockWrites.valid,validAt,dec,List.all_eq_true] at good ok
  have h := good _ edge
  simp only [BlockWrites.validEdge,Bool.and_eq_true,List.contains_iff_mem] at h
  refine ⟨h.1,ok _ edge,?_⟩
  intro a eq
  subst e
  exact List.contains_iff_mem.mp h.2

theorem project {r : ROM} {pcs : List Nat}
    (flow : BlockWrites.checked r pcs = true)
    (index : Index.checked r pcs = true) (jump : Head.SafeDispatch r)
    (run : Run r p m s n t) (mem : p ∈ pcs)
    (save : Bool) (ctx : (!save || context p) = true) (start : Fits (pre p save) m s) :
    Trace r p m n ∧ Fits (post p save) n t := by
  induction run generalizing save with
  | done d =>
    have ok := atPC index mem ctx
    simp only [validAt,d] at ok
    exact ⟨.done d,weaken start ok⟩
  | pass d edge guard _ ih =>
    obtain ⟨dest,ok,_⟩ := successor flow index mem ctx d edge
    simp only [edgeOK] at ok
    obtain ⟨tr,finish⟩ := follow ok (next_sound _ _ _ _ guard start) (ih dest)
    exact ⟨.pass d edge tr,finish⟩
  | @store _ _ _ _ _ _ _ v free _ _ d edge off _ ih =>
    obtain ⟨dest,ok,_⟩ := successor flow index mem ctx d edge
    simp only [edgeOK,Bool.and_eq_true,Bool.not_eq_true'] at ok
    have guard := ok.1.1
    have step := store_sound (v := v) (free := free) (fun eq => by rw [guard] at eq; contradiction)
      start off ok.1.2
    obtain ⟨tr,finish⟩ := follow ok.2 step.2 (ih dest)
    exact ⟨.store d edge step.1 tr,finish⟩
  | call d edge _ _ callee caller =>
    obtain ⟨dest,ok,target⟩ := successor flow index mem ctx d edge
    simp only [edgeOK,Bool.and_eq_true] at ok
    obtain ⟨sub,mid⟩ := callee (target _ rfl) _ ok.1.1 (weaken start ok.1.2)
    obtain ⟨tr,finish⟩ := follow ok.2 mid (caller dest)
    exact ⟨.call d edge sub tr,finish⟩
  | jump arrive _ ih =>
    have ok := atPC index mem ctx
    simp only [BlockWrites.checked,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at flow
    simp only [Index.checked,Bool.and_eq_true,beq_iff_eq] at index
    simp only [validAt,index.1,Bool.and_eq_true,List.all_eq_true] at ok
    have target := Head.destination jump arrive
    obtain ⟨tr,finish⟩ := follow (ok.2 _ target) start (ih (flow.1.2 _ target))
    exact ⟨.jump arrive tr,finish⟩

/-- A prefix stops at an instruction boundary, possibly inside a
callee. Completed calls still need matched returns. -/
inductive Prefix (r : ROM) (goal : Nat) (last : RAM) (regs : Reg) :
    Nat → RAM → Reg → Prop where
  | stop : Prefix r goal last regs goal last regs
  | pass : instruction r p = .edges xs → (.pass,q) ∈ xs →
      ((op r p q).taken = true → s.zero = false) →
      Prefix r goal last regs q m (advance (op r p q) m s free) →
      Prefix r goal last regs p m s
  | store : instruction r p = .edges xs → (.store a,q) ∈ xs →
      Offset (source r p) s k →
      Prefix r goal last regs q (write m (a+k) (value r p s v)) (advance (op r p q) m s free) →
      Prefix r goal last regs p m s
  | enter : instruction r p = .edges xs → (.call a,q) ∈ xs →
      Prefix r goal last regs a m s → Prefix r goal last regs p m s
  | call : instruction r p = .edges xs → (.call a,q) ∈ xs →
      Run r a m s u w → Prefix r goal last regs q u w → Prefix r goal last regs p m s
  | jump : Head.Arrives r q → Prefix r goal last regs q m s →
      Prefix r goal last regs 0x8e16 m s

theorem Prefix.fits {r : ROM} {pcs : List Nat}
    (flow : BlockWrites.checked r pcs = true)
    (index : Index.checked r pcs = true) (jump : Head.SafeDispatch r)
    (run : Prefix r goal last regs p m s) (mem : p ∈ pcs)
    (save : Bool) (ctx : (!save || context p) = true) (start : Fits (pre p save) m s) :
    ∃ c, Fits (pre goal c) last regs := by
  induction run generalizing save with
  | stop => exact ⟨save,start⟩
  | pass d edge guard _ ih =>
    obtain ⟨dest,ok,_⟩ := successor flow index mem ctx d edge
    simp only [edgeOK,link,Bool.and_eq_true] at ok
    exact ih dest save ok.1.1 (weaken (next_sound _ _ _ _ guard start) ok.1.2)
  | @store _ _ _ _ _ _ _ v free d edge off _ ih =>
    obtain ⟨dest,ok,_⟩ := successor flow index mem ctx d edge
    simp only [edgeOK,link,Bool.and_eq_true,Bool.not_eq_true'] at ok
    have step := store_sound (v := v) (free := free)
      (fun eq => by rw [ok.1.1] at eq; contradiction) start off ok.1.2
    exact ih dest save ok.2.1.1 (weaken step.2 ok.2.1.2)
  | enter d edge _ ih =>
    obtain ⟨_,ok,target⟩ := successor flow index mem ctx d edge
    simp only [edgeOK,Bool.and_eq_true] at ok
    exact ih (target _ rfl) _ ok.1.1 (weaken start ok.1.2)
  | call d edge callee _ ih =>
    obtain ⟨dest,ok,target⟩ := successor flow index mem ctx d edge
    simp only [edgeOK,link,Bool.and_eq_true] at ok
    have mid := project flow index jump callee (target _ rfl) _ ok.1.1 (weaken start ok.1.2)
    exact ih dest save ok.2.1.1 (weaken mid.2 ok.2.1.2)
  | jump arrive _ ih =>
    have ok := atPC index mem ctx
    simp only [BlockWrites.checked,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at flow
    simp only [Index.checked,Bool.and_eq_true,beq_iff_eq] at index
    simp only [validAt,index.1,Bool.and_eq_true,List.all_eq_true] at ok
    have target := Head.destination jump arrive
    have edge := ok.2 _ target
    simp only [link,Bool.and_eq_true] at edge
    exact ih (flow.1.2 _ target) save edge.1.1 (weaken start edge.1.2)

end Speedrun.Selector.Index
#print axioms Speedrun.Selector.Index.Prefix.fits
