import Speedrun.ScoreTrace

namespace Speedrun.Selector.Score
open Background BlockWrites

theorem forward (ok : link p q tag = true) (ready : Ready p m)
    (regs : holds tag s) (same : ∀ i ∈ live p q, m i = u i)
    : Ready q u ∧ holds (mark q) s := by
  simp only [link,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at ok
  have next : Ready q u := by
    intro i mem
    rw [← same i (List.mem_append_left _ mem)]
    exact ready i (member ok.1.1 mem)
  have h : holds (mark q) s := by
    rcases ok.2 with empty|rfl
    · rw [empty]; trivial
    · exact regs
  exact ⟨next,h⟩

private theorem follow (ok : link p q tag = true) (ready : Ready p m)
    (regs : holds tag s) (same : ∀ i ∈ live p q, m i = u i)
    (ih : Ready q u → holds (mark q) s → Index.Run r q u s n t ∧ Stable q u n) :
    Index.Run r q u s n t ∧ Stable p m n := by
  obtain ⟨next,h⟩ := forward ok ready regs same
  simp only [link,Bool.and_eq_true] at ok
  obtain ⟨run,keep⟩ := ih next h
  exact ⟨run,fun i mem =>
    (same i (List.mem_append_right _ mem)).trans (keep i (member ok.1.2 mem))⟩

theorem update (ok : step r p q = true) (ready : Ready p m)
    (regs : holds (mark p) s) (upd : Update (change r p q) m s t) :
    link p q (output (change r p q) (mark p)) = true ∧
      holds (output (change r p q) (mark p)) t := by
  simp only [step,Bool.and_eq_true,List.contains_iff_mem] at ok
  refine ⟨ok.2,sound _ (ready 0x753 ok.1.2) ?_ upd regs⟩
  intro eq
  have mem := ok.1.1
  rw [eq] at mem
  exact ready 0x398 (List.contains_iff_mem.mp mem)

theorem project {r : ROM} {pcs : List Nat}
    (flow : BlockWrites.checked r pcs = true)
    (score : Score.checked r pcs = true) (indirect : instruction r 0x8e16 = .unknown)
    (jump : Head.SafeDispatch r) (run : Run r p m s n t) (mem : p ∈ pcs)
    (ready : Ready p m) (regs : holds (mark p) s) :
    Index.Run r p m s n t ∧ Stable p m n := by
  simp only [BlockWrites.checked,Bool.and_eq_true,List.all_eq_true,List.contains_iff_mem] at flow
  simp only [Score.checked,List.all_eq_true] at score
  have successor {i xs e q} (member : i ∈ pcs)
      (dec : instruction r i = .edges xs) (edge : (e,q) ∈ xs) :
      q ∈ pcs ∧ edgeOK r i (e,q) = true ∧
        (∀ a, e = .call a → a ∈ pcs) := by
    have good := flow.2 i member
    have ok := score i member
    simp only [BlockWrites.valid,Score.valid,dec,List.all_eq_true] at good ok
    have h := good _ edge
    simp only [BlockWrites.validEdge,Bool.and_eq_true,List.contains_iff_mem] at h
    refine ⟨h.1,ok _ edge,?_⟩
    intro a eq
    subst e
    exact List.contains_iff_mem.mp h.2
  induction run with
  | done d => exact ⟨.done d,fun _ _ => rfl⟩
  | pass d edge guard upd _ _ ih =>
    obtain ⟨dest,ok,_⟩ := successor mem d edge
    obtain ⟨conn,next⟩ := update ok ready regs upd
    obtain ⟨tr,stable⟩ := follow conn ready next (fun _ _ => rfl) (ih dest)
    exact ⟨.pass d edge guard tr,stable⟩
  | @store p xs q m s a addr v free _ _ d edge writeAt upd _ _ ih =>
    obtain ⟨dest,ok,_⟩ := successor mem d edge
    simp only [edgeOK,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    obtain ⟨conn,next⟩ := update ok.1.1 ready regs upd
    obtain ⟨lo,hi,idx⟩ := offset ok.1.2 ready regs writeAt
    have same : ∀ i ∈ live p q, m i = write m addr (Index.value r p s v) i := by
      intro i liveAt
      have := ok.2 _ liveAt
      simp [write,show i ≠ addr by omega]
    obtain ⟨tr,stable⟩ := follow conn ready next same (ih dest)
    refine ⟨.store (free := free) (v := v) d edge idx ?_,stable⟩
    rw [Nat.add_sub_of_le lo]
    exact tr
  | call d edge _ _ callee caller =>
    obtain ⟨dest,ok,target⟩ := successor mem d edge
    simp only [edgeOK,Bool.and_eq_true] at ok
    have linkCall := ok.1.2
    simp only [link,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at linkCall
    obtain ⟨sub,keep⟩ := callee (target _ rfl) (fun i h => ready i (member linkCall.1.1 h))
      (by rcases linkCall.2 with h|h; rw [h]; trivial; rw [← h]; exact regs)
    obtain ⟨tr,stable⟩ := follow ok.1.1 ready (by trivial)
      (fun i h => keep i (member ok.2 h)) (caller dest)
    exact ⟨.call d edge sub tr,stable⟩
  | jump arrive _ ih =>
    have ok := score _ mem
    simp only [Score.valid,indirect,Bool.and_eq_true,List.all_eq_true] at ok
    have target := Head.destination jump arrive
    obtain ⟨tr,stable⟩ := follow (ok.2 _ target) ready regs
      (fun _ _ => rfl) (ih (flow.1.2 _ target))
    exact ⟨.jump arrive tr,stable⟩

end Speedrun.Selector.Score

#print axioms Speedrun.Selector.Score.project
