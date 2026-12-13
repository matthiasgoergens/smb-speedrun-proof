import Speedrun.Helper

namespace Speedrun.Warps.Skid.Scroll
open Selector Selector.Background

/-- The screen-edge clamp contains LDA #0 followed by STA $57.
Check both instructions and treat the pair as one step. Any entry
directly at the store must pass the ordinary store check. -/
def reset (r : ROM) (p : Nat) :=
  r p == 0xa9 && r (p+1) == 0 && r (p+2) == 0x85 && r (p+3) == 0x57

def instruction (r : ROM) (p : Nat) : Flow :=
  if reset r p then .unknown else
  match r p with
  | 0xc5 | 0xf5 => .edges [(.pass,p+2)]
  | 0x6d | 0x7d | 0xed => .edges [(.pass,p+3)]
  | 0x99 => .edges [(.store (r (p+1) + 256*r (p+2)),p+3)]
  | _ => decode r p

def width (r : ROM) (p : Nat) : Nat := if r p = 0x99 then 255 else 0

def Active (p : Nat) := p ≠ 0xdcc1 ∧ p ≠ 0xdcf6 ∧ p ≠ 0xb15d

/-- Overapproximate branches, call returns, indexed stores and
registers. Stop at probe entry or a return, leaving stack traffic
implicit. The two other exits cannot reach the head probe. -/
inductive Trace (r : ROM) : Nat → RAM → RAM → Prop where
  | probe : Trace r 0xdcc1 m m
  | done : instruction r p = .ret → Trace r p m m
  | clear : Active p → reset r p = true → Trace r (p+4) (write m 0x57 0) n → Trace r p m n
  | pass : Active p → instruction r p = .edges xs → (.pass,q) ∈ xs →
      Trace r q m n → Trace r p m n
  | store : Active p → instruction r p = .edges xs → (.store a,q) ∈ xs → k ≤ width r p →
      Trace r q (write m ((a+k)%2048) b) n → Trace r p m n
  /-- A prefix ending in a callee, in particular the head probe
  reached inside JSR $DC64 before control returns to $B15D. -/
  | enter : Active p → instruction r p = .edges xs → (.call a,q) ∈ xs →
      Trace r a m n → Trace r p m n
  | call : Active p → instruction r p = .edges xs → (.call a,q) ∈ xs →
      Trace r a m t → Trace r q t n → Trace r p m n

def reaches (pcs : List Nat) (p : Nat) :=
  pcs.contains p || p == 0xdcc1 || p == 0xdcf6 || p == 0xb15d

def edgeOK (r : ROM) (pcs : List Nat) (p : Nat) (edge : Event × Nat) :=
  reaches pcs edge.2 && match edge.1 with
    | .pass => true
    | .call a => pcs.contains a
    | .store a => a + width r p < 2048 &&
        (a + width r p < 0x45 || 0x45 < a) && (a + width r p < 0x57 || 0x57 < a) &&
        (a + width r p < 0x705 || 0x705 < a) && (a + width r p < 0x700 || 0x700 < a)
    | .transfer _ => false

def valid (r : ROM) (pcs : List Nat) (p : Nat) :=
  if reset r p then reaches pcs (p+4) else
  match instruction r p with
  | .ret => true
  | .edges xs => xs.all (edgeOK r pcs p)
  | .unknown => false

def checked (r : ROM) (pcs : List Nat) :=
  pcs.contains 0xb14c && pcs.all (valid r pcs)

def Code (r : ROM) := ∃ pcs, checked r pcs = true

def Stable (m n : RAM) :=
  m 0x45 = n 0x45 ∧ (m 0x57 = n 0x57 ∨ n 0x57 = 0)

theorem stableForce (code : Code r) (path : Trace r 0xb14c m n) :
    Stable m n ∧ m 0x705 = n 0x705 ∧ m 0x700 = n 0x700 := by
  obtain ⟨pcs,proof⟩ := code
  simp only [checked,Bool.and_eq_true,List.contains_iff_mem,List.all_eq_true] at proof
  have member {p} (start : reaches pcs p = true) (active : Active p) : p ∈ pcs := by
    simp [reaches,active.1,active.2.1,active.2.2] at start
    exact start
  have edge {p xs e q} (mem : p ∈ pcs) (d : instruction r p = .edges xs)
      (h : (e,q) ∈ xs) : edgeOK r pcs p (e,q) = true := by
    have ok := proof.2 p mem
    have no : reset r p = false := by
      cases eq : reset r p
      · rfl
      · simp [instruction,eq] at d
    simp only [valid,no,Bool.false_eq_true,↓reduceIte,d,List.all_eq_true] at ok
    exact ok _ h
  suffices ∀ p a b, Trace r p a b → reaches pcs p = true → Stable a b ∧ a 0x705 = b 0x705 ∧ a 0x700 = b 0x700 by
    exact this _ _ _ path (by simp [reaches,proof.1])
  intro p a b run
  induction run with
  | probe | done => intro; exact ⟨⟨rfl,.inl rfl⟩,rfl,rfl⟩
  | @clear p m n active clr _ ih =>
    intro start
    have ok := proof.2 p (member start active)
    simp [valid,clr] at ok
    obtain ⟨⟨dir,speed⟩,force⟩ := ih ok
    simp [write] at dir speed force
    exact ⟨⟨dir,.inr (by grind)⟩,force⟩
  | pass active d h _ ih =>
    intro start
    exact ih (Bool.and_eq_true _ _ |>.mp (edge (member start active) d h)).1
  | @store p xs q k m a b n active d h index _ ih =>
    intro start
    have ok := edge (member start active) d h
    simp only [edgeOK,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
    have dir : 0x45 ≠ (a+k)%2048 := by omega
    have speed : 0x57 ≠ (a+k)%2048 := by omega
    have force : 0x705 ≠ (a+k)%2048 := by omega
    have saved : 0x700 ≠ (a+k)%2048 := by omega
    simpa [Stable,write,dir,speed,force,saved] using ih ok.1
  | enter active d h _ sub =>
    intro start
    have ok := edge (member start active) d h
    simp only [edgeOK,Bool.and_eq_true] at ok
    exact sub (by simp only [reaches,ok.2,Bool.true_or])
  | call active d h _ _ sub after =>
    intro start
    have ok := edge (member start active) d h
    simp only [edgeOK,Bool.and_eq_true] at ok
    have one := sub (by simp only [reaches,ok.2,Bool.true_or])
    have two := after ok.1
    unfold Stable at *
    grind

theorem stable (code : Code r) (path : Trace r 0xb14c m n) : Stable m n :=
  (stableForce code path).1

/-- A control-flow witness for the scroll model. Record which branch
successor to take (zero for fall-through), and distinguish calls
that return from the call containing the head probe. -/
inductive Route where
  | probe
  | ret
  | next (choice : Nat) (tail : Route)
  | call (body tail : Route)
  | enter (body : Route)

def Route.steps : Nat → Route → Route
  | 0, rest => rest
  | n+1, rest => .next 0 (steps n rest)

def active (p : Nat) := p != 0xdcc1 && p != 0xdcf6 && p != 0xb15d

def accepts (r : ROM) (p : Nat) : Route → Bool
  | .probe => p == 0xdcc1
  | .ret => instruction r p == .ret
  | .next i tail => active p && match instruction r p with
    | .edges xs => match xs[i]? with
      | some (.pass,q) | some (.store _,q) => accepts r q tail
      | _ => false
    | _ => false
  | .call body tail => active p && match instruction r p with
    | .edges [(.call a,q)] => accepts r a body && accepts r q tail
    | _ => false
  | .enter body => active p && match instruction r p with
    | .edges [(.call a,_)] => accepts r a body
    | _ => false

/-- Witness only the abstract trace. Each arbitrary store may write
back the old value. The screen clamp is absent from this sample. -/
theorem witness (ok : accepts r p route = true) (m : RAM) : Trace r p m m := by
  have live {q : Nat} (h : active q = true) : Active q := by
    simpa [active,Active,and_assoc] using h
  induction route generalizing p with
  | probe =>
    simp [accepts] at ok
    subst p
    exact .probe
  | ret => exact .done (by simpa [accepts] using ok)
  | next i tail ih =>
    simp only [accepts,Bool.and_eq_true] at ok
    obtain ⟨a,h⟩ := ok
    split at h <;> try contradiction
    rename_i xs d
    split at h <;> try contradiction
    · rename_i q edge
      exact .pass (live a) d (List.mem_of_getElem? edge) (ih h)
    · rename_i addr q edge
      have restore : write m ((addr+0)%2048) (m (addr%2048)) = m := by
        funext j
        simp [write]
        grind
      apply Trace.store (live a) d (List.mem_of_getElem? edge) (Nat.zero_le _)
        (b := m (addr%2048))
      rw [restore]
      exact ih h
  | call body tail sub after =>
    simp only [accepts,Bool.and_eq_true] at ok
    obtain ⟨a,h⟩ := ok
    split at h <;> try contradiction
    rename_i target q d
    obtain ⟨first,last⟩ := Bool.and_eq_true _ _ |>.mp h
    exact .call (live a) d (List.mem_singleton_self _) (sub first) (after last)
  | enter body sub =>
    simp only [accepts,Bool.and_eq_true] at ok
    obtain ⟨a,h⟩ := ok
    split at h <;> try contradiction
    rename_i target q d
    exact .enter (live a) d (List.mem_singleton_self _) (sub h)

end Speedrun.Warps.Skid.Scroll
#print axioms Speedrun.Warps.Skid.Scroll.stable
