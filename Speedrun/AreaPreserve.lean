import Speedrun.AreaWrites

namespace Speedrun.Selector.AreaWrites
open Background

def Ready (render : Bool) (p : Nat) (m : RAM) :=
  if render then p = 0x89c2 → m 0x773 = 6 else m 0x773 ≠ 6

def Result (render : Bool) (n : RAM) :=
  if render then n 0x773 = 6 else n 0x773 ≠ 6

theorem preserve (code : checked r pcs render) (tr : Trace r p m n)
    (mem : contains pcs p = true) (start : Ready render p m) :
    n 0x71f = m 0x71f ∧ Result render n := by
  have atPC {j : Nat} (inside : contains pcs j = true) : valid r pcs render j = true :=
    List.all_eq_true.mp (code _) j (List.contains_iff_mem.mp inside)
  have next {j xs e q} (inside : contains pcs j = true)
      (d : instruction r j = .edges xs) (edge : (e,q) ∈ xs) :
      contains pcs q = true ∧ edgeOK r pcs render j (e,q) = true := by
    have h := atPC inside
    simp only [valid,d,Bool.and_eq_true,List.all_eq_true] at h
    have ok := h.2 _ edge
    exact ⟨(Bool.and_eq_true _ _ |>.mp ok).1,ok⟩
  induction tr with
  | done ret =>
    have ok := atPC mem
    simp only [valid,ret] at ok
    cases render <;> simp_all [Ready,Result]
  | @pass p xs q m n d edge _ ih =>
    obtain ⟨dest,ok⟩ := next mem d edge
    have eq : passRAM p q m 0x71f = m 0x71f := by
      unfold passRAM
      split <;> rfl
    have same : passRAM p q m 0x773 = m 0x773 := by
      unfold passRAM
      split <;> rfl
    rw [← eq]
    apply ih dest
    cases render <;> simp_all [Ready,edgeOK]
  | @store p xs q k a m b n d edge bound _ ih =>
    obtain ⟨dest,ok⟩ := next mem d edge
    simp only [edgeOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    have lo : 0x71f ≠ a+k := by omega
    have hi : 0x773 ≠ a+k := by omega
    have ready : Ready render q (put m (a+k) b) := by
      cases render
      · simpa [Ready,put,hi] using start
      · have := ok.2.2
        simp at this
        simp [Ready,this]
    simpa [put,lo] using ih dest ready
  | call d edge _ _ sub rest =>
    obtain ⟨dest,ok⟩ := next mem d edge
    simp only [edgeOK,Bool.and_eq_true,Bool.not_eq_true'] at ok
    obtain ⟨target,rfl⟩ := ok.2
    obtain ⟨first,ready⟩ := sub target start
    obtain ⟨last,ctrl⟩ := rest dest ready
    exact ⟨last.trans first,ctrl⟩
  | @control p xs q m b n d edge _ ih =>
    obtain ⟨dest,ok⟩ := next mem d edge
    have ready : Ready render q (put m 0x773 (BitVec.ofNat 8 b)) := by
      cases render <;> simp [edgeOK] at ok <;> simp [Ready,put,ok]
    exact ih dest ready

end Speedrun.Selector.AreaWrites

#print axioms Speedrun.Selector.AreaWrites.preserve
