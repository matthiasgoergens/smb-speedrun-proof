import Speedrun.Helper
import Speedrun.Buffer

namespace Speedrun.Selector.Probe
open Background

inductive Stage where
  | ordinary | front | lookup | back
  deriving DecidableEq

def stage (p : Nat) :=
  if 0xe3e8 ≤ p ∧ p ≤ 0xe408 then Stage.front
  else if 0xe40b ≤ p ∧ p ≤ 0xe431 then .back
  else if 0x9be1 ≤ p ∧ p ≤ 0x9bf5 then .lookup
  else .ordinary

/-- At the column lookup JSR, retain the bytes computed from the
accumulator and carry at $E404. Both are arbitrary, as is the byte
saved by the caller. Keep the surrounding instruction trace as well. -/
def Lookup (r : ROM) (p : Nat) (u : RAM) :=
  p = 0xe408 → ∃ s x saved, ∀ test, Buffer.probe r s x saved test = test (u 6) (u 7)

inductive Run (r : ROM) : Helper where
  | done : decode r p = .ret → Run r p m m
  | pass : decode r p = .edges xs → (.pass,q) ∈ xs → Run r q m n → Run r p m n
  | store : decode r p = .edges xs → (.store a,q) ∈ xs →
      Run r q (write m (a % 2048) b) n → Run r p m n
  | call : decode r p = .edges xs → (.call a,q) ∈ xs →
      Run r a m u → Lookup r p u → Run r q u n → Run r p m n

def edgeOK (p : Nat) (edge : Event × Nat) :=
  let q := edge.2
  match edge.1 with
  | .pass => stage p == stage q
  | .store a => stage p == stage q && (stage p == Stage.lookup || a % 2048 != 7)
  | .call a =>
    if p = 0xe408 then a == 0x9be1 && q == 0xe40b
    else stage p == Stage.ordinary && stage a == Stage.ordinary && stage q == Stage.ordinary
  | .transfer _ => false

def valid (r : ROM) (p : Nat) :=
  match decode r p with
  | .ret => stage p != Stage.front
  | .edges xs => xs.all (edgeOK p)
  | .unknown => false

def checked (r : ROM) (pcs : List Nat) := pcs.all (valid r)

def Result (st : Stage) (m n : RAM) :=
  match st with
  | .ordinary => m 7 = n 7
  | .front => n 7 = 5
  | .lookup => True
  | .back => m 7 = n 7

theorem project {r : ROM} {pcs : List Nat} (buffer : Buffer.Code r)
    (calls : coverage r pcs = true) (proof : Probe.checked r pcs = true)
    (run : Run r p m n) (mem : p ∈ pcs) :
    Returns r p m n ∧ Result (stage p) m n := by
  simp only [coverage,Bool.and_eq_true,List.all_eq_true] at calls
  simp only [Probe.checked,List.all_eq_true] at proof
  have successor {i xs e q} (member : i ∈ pcs)
      (dec : decode r i = .edges xs) (edge : (e,q) ∈ xs) :
      q ∈ pcs ∧ edgeOK i (e,q) = true ∧ (∀ a, e = .call a → a ∈ pcs) := by
    have good := calls.2 i member
    have ok := proof i member
    simp only [Background.checked,Probe.valid,dec,List.all_eq_true] at good ok
    have h := good _ edge
    simp only [closed,Bool.and_eq_true,List.contains_iff_mem] at h
    refine ⟨h.1,ok _ edge,?_⟩
    intro a eq
    subst e
    exact List.contains_iff_mem.mp h.2
  induction run with
  | @done i _ d =>
    have ok := proof _ mem
    simp only [Probe.valid,d,bne_iff_ne] at ok
    refine ⟨.done d,?_⟩
    cases eq : stage i <;> simp_all [Result]
  | pass d edge _ ih =>
    obtain ⟨dest,ok,_⟩ := successor mem d edge
    simp only [edgeOK,beq_iff_eq] at ok
    exact ⟨.pass d edge (ih dest).1,ok.symm ▸ (ih dest).2⟩
  | @store i _ q _ a _ _ d edge _ ih =>
    obtain ⟨dest,ok,_⟩ := successor mem d edge
    simp only [edgeOK,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at ok
    obtain ⟨tr,h⟩ := ih dest
    refine ⟨.store d edge tr,?_⟩
    rw [← ok.1] at h
    rcases ok.2 with inner|ne
    · rw [inner]; trivial
    cases eq : stage i <;> simp [eq,Result,write,Ne.symm ne] at h ⊢ <;> assumption
  | @call i _ q a m u n d edge _ link _ sub after =>
    obtain ⟨dest,ok,target⟩ := successor mem d edge
    obtain ⟨callee,h⟩ := sub (target _ rfl)
    obtain ⟨caller,k⟩ := after dest
    refine ⟨.call d edge callee caller,?_⟩
    simp only [edgeOK] at ok
    split at ok
    · rename_i here
      simp only [Bool.and_eq_true,beq_iff_eq] at ok
      obtain ⟨s,x,saved,evaluate⟩ := link here
      have hi := evaluate (fun _ b => b == 5)
      rw [buffer] at hi
      have high : u 7 = 5 := beq_iff_eq.mp (hi.symm.trans rfl)
      rw [ok.2] at k
      rw [here]
      change u 7 = n 7 at k
      exact Eq.trans (Eq.symm k) high
    · simp only [Bool.and_eq_true,beq_iff_eq] at ok
      rw [ok.1.1]
      rw [ok.1.2] at h
      rw [ok.2] at k
      exact Eq.trans h k

end Speedrun.Selector.Probe
