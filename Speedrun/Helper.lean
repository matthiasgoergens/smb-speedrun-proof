import Speedrun.BackgroundCap

namespace Speedrun.Selector.Background

/-- A finite execution with matched JSR/RTS. Forget registers, flags,
and stack page traffic. Include both outcomes of every conditional
branch and every byte value for direct stores. -/
inductive Returns (rom : ROM) : Helper where
  | done : decode rom p = .ret → Returns rom p m m
  | pass : decode rom p = .edges xs → (.pass,q) ∈ xs →
      Returns rom q m n → Returns rom p m n
  | store : decode rom p = .edges xs → (.store a,q) ∈ xs →
      Returns rom q (write m (a % 2048) b) n → Returns rom p m n
  | call : decode rom p = .edges xs → (.call a,q) ∈ xs →
      Returns rom a m t → Returns rom q t n → Returns rom p m n

def closed (pcs : List Nat) (edge : Event × Nat) :=
  pcs.contains edge.2 && match edge.1 with
    | .call a => pcs.contains a
    | .store a => a < 2048 && quiet (.store a)
    | .pass => true
    | .transfer _ => false

def checked (rom : ROM) (pcs : List Nat) (p : Nat) :=
  match decode rom p with
  | .ret => true
  | .edges xs => xs.all (closed pcs)
  | .unknown => false

def coverage (rom : ROM) (pcs : List Nat) :=
  helpers.all pcs.contains && pcs.all (checked rom pcs)

theorem preserves_cell {rom : ROM} {pcs : List Nat} (proof : coverage rom pcs = true)
    (run : Returns rom a m n) (start : a ∈ pcs)
    (i : Nat) (protectedCell : quiet (.store i) = false) : m i = n i := by
  have next {p xs e q} (mem : p ∈ pcs) (d : decode rom p = .edges xs)
      (edge : (e,q) ∈ xs) : closed pcs (e,q) = true := by
    have ok := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp proof).2 p mem
    simp only [checked,d,List.all_eq_true] at ok
    exact ok _ edge
  induction run with
  | done => rfl
  | pass d edge _ ih =>
    have h := next start d edge
    simp [closed] at h
    exact ih h
  | @store p xs q _ addr b _ d edge _ ih =>
    have h := next start d edge
    simp only [closed,Bool.and_eq_true,List.contains_iff_mem,decide_eq_true_eq] at h
    have ne : i ≠ addr % 2048 := by
      rw [Nat.mod_eq_of_lt h.2.1]
      intro eq
      rw [eq,h.2.2] at protectedCell
      contradiction
    exact Eq.trans (by simp [write,ne]) (ih h.1)
  | call d edge _ _ callee caller =>
    have h := next start d edge
    simp [closed] at h
    exact (callee h.2).trans (caller h.1)

/-- Leave the head-block routine as the only opaque call. -/
def withHead (rom : ROM) (head : RAM → RAM → Prop) : Helper :=
  fun a => if a = 0xbced then head else Returns rom a

theorem helper_preserves {rom : ROM} {pcs : List Nat} (proof : coverage rom pcs = true)
    {head : RAM → RAM → Prop} (keep : ∀ m n, head m n → Same m n) :
    Preserves (withHead rom head) := by
  intro a m n ok run
  simp only [quiet,List.contains_iff_mem,List.mem_cons] at ok
  unfold withHead at run
  split at run
  · exact keep _ _ run
  · rename_i ne
    have start := List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp proof).1 a (ok.resolve_left ne)
    have eq := preserves_cell proof run (List.contains_iff_mem.mp start)
    simp only [Same,coord,position,velocity,eq 0x6d rfl,
      eq 0x86 rfl,eq 0x400 rfl,eq 0x57 rfl,
      and_self]

end Speedrun.Selector.Background

#print axioms Speedrun.Selector.Background.helper_preserves
