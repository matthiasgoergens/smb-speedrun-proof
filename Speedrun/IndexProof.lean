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

theorem project {r : ROM} {pcs : List Nat}
    (flow : BlockWrites.checked r pcs = true)
    (index : Index.checked r pcs = true) (jump : Head.SafeDispatch r)
    (run : Run r p m s n t) (mem : p ∈ pcs)
    (save : Bool) (ctx : (!save || context p) = true) (start : Fits (pre p save) m s) :
    Trace r p m n ∧ Fits (post p save) n t := by
  simp only [BlockWrites.checked,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at flow
  simp only [Index.checked,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at index
  have atPC {i c} (member : i ∈ pcs) (contextOK : (!c || context i) = true) :
      validAt r i c = true := by
    have good := index.2 i member
    unfold Index.valid at good
    cases c <;> simp_all
  have successor {i c xs e q} (member : i ∈ pcs) (contextOK : (!c || context i) = true)
      (dec : instruction r i = .edges xs) (edge : (e,q) ∈ xs) :
      q ∈ pcs ∧ edgeOK r i c (e,q) = true ∧
        (∀ a, e = .call a → a ∈ pcs) := by
    have good := flow.2 i member
    have ok := atPC member contextOK
    simp only [BlockWrites.valid,validAt,dec,List.all_eq_true] at good ok
    have h := good _ edge
    simp only [BlockWrites.validEdge,Bool.and_eq_true,List.contains_iff_mem] at h
    refine ⟨h.1,ok _ edge,?_⟩
    intro a eq
    subst e
    exact List.contains_iff_mem.mp h.2
  induction run generalizing save with
  | done d =>
    have ok := atPC mem ctx
    simp only [validAt,d] at ok
    exact ⟨.done d,weaken start ok⟩
  | pass d edge guard _ ih =>
    obtain ⟨dest,ok,_⟩ := successor mem ctx d edge
    simp only [edgeOK] at ok
    obtain ⟨tr,finish⟩ := follow ok (next_sound _ _ _ _ guard start) (ih dest)
    exact ⟨.pass d edge tr,finish⟩
  | @store _ _ _ _ _ _ _ v free _ _ d edge off _ ih =>
    obtain ⟨dest,ok,_⟩ := successor mem ctx d edge
    simp only [edgeOK,Bool.and_eq_true,Bool.not_eq_true'] at ok
    have guard := ok.1.1
    have step := store_sound (v := v) (free := free) (fun eq => by rw [guard] at eq; contradiction)
      start off ok.1.2
    obtain ⟨tr,finish⟩ := follow ok.2 step.2 (ih dest)
    exact ⟨.store d edge step.1 tr,finish⟩
  | call d edge _ _ callee caller =>
    obtain ⟨dest,ok,target⟩ := successor mem ctx d edge
    simp only [edgeOK,Bool.and_eq_true] at ok
    obtain ⟨sub,mid⟩ := callee (target _ rfl) _ ok.1.1 (weaken start ok.1.2)
    obtain ⟨tr,finish⟩ := follow ok.2 mid (caller dest)
    exact ⟨.call d edge sub tr,finish⟩
  | jump arrive _ ih =>
    have ok := atPC mem ctx
    simp only [validAt,index.1,Bool.and_eq_true,List.all_eq_true] at ok
    have target := Head.destination jump arrive
    obtain ⟨tr,finish⟩ := follow (ok.2 _ target) start (ih (flow.1.2 _ target))
    exact ⟨.jump arrive tr,finish⟩

end Speedrun.Selector.Index
