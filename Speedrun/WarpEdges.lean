import Speedrun.WarpGate
import Speedrun.WarpRoute

namespace Speedrun.Warps.WarpEdges
open WarpGate

/-- Count the activations available after the most recent text write.
Allow repeated text commands and arbitrary sources of scroll locks. -/
inductive History (text col edge : Nat) : Nat → Nat → Prop where
  | load : History text col edge 0 0
  | bump (prev : History text col edge n v) : History text col edge (n+1) ((v+1)%256)
  | write (prev : History text col edge n v) (bound : s ≤ edge) (call : Parsed s col) :
      History text col edge n text

theorem values (h : History text col edge n v) (few : n ≤ 1) (small : text ≤ 6) :
    v ≤ n ∨ (text ≤ v ∧ v ≤ text+n ∧ 16*(col+2-col%2) ≤ edge+384) := by
  induction h with
  | load => simp
  | bump prev ih =>
    have := ih (by omega)
    omega
  | write prev bound call ih =>
    obtain ⟨r,t,m,core⟩ := call
    have := paid m
    have := aligned m
    omega

/-- The lock-based alternative in 1-2 also allows at most one
increment before the text and at most one after it. -/
private theorem register (h : Register layout edge rest lock v) :
    (rest = layout ∧ lock = false ∧ v = 0) ∨
    (rest = [.warp 198] ∧ v + lock.toNat ≤ 1) ∨
    (rest = [] ∧ (v + lock.toNat ≤ 1 ∨ v = 4 ∨ (v = 5 ∧ lock = false))) := by
  induction h with
  | load => exact .inl ⟨rfl,rfl,rfl⟩
  | @skip cmd rest locked v prev ih =>
    simp [layout] at ih ⊢
    grind
  | @toggle c rest locked v s prev bound call ih =>
    simp [layout] at ih ⊢
    grind
  | bump prev ih =>
    simp [layout] at ih ⊢
    grind
  | @write c rest locked v s prev bound call ih =>
    simp [layout] at ih ⊢
    grind

theorem first (h : Origin layout 1 edge v) : v ≤ 1 ∨ v = 4 ∨ v = 5 := by
  rcases h with ⟨_,_,r⟩ | ⟨n,few,e⟩
  · have := register r
    omega
  · have history : History 4 198 edge n v := by
      clear few
      induction e with
      | load => exact .load
      | bump _ ih => exact .bump ih
      | write _ member bound call ih =>
        simp [layout] at member
        subst_vars
        exact .write ih bound call
    have := values history few (by decide)
    omega

def Underground (edge v : Nat) := ∃ n ≤ 1, History 5 230 edge n v
def Ground (edge v : Nat) := History 6 70 edge 0 v

theorem fourth (h : Underground edge v ∨ Ground edge v) : v ≤ 1 ∨ v = 5 ∨ v = 6 := by
  rcases h with ⟨n,few,e⟩ | e
  · have := values e few (by decide)
    omega
  · have := values e (by decide) (by decide)
    omega

theorem one_hop (h : Origin layout 1 edge v) (on : v ≠ 0) :
    Hop 1 (destination v pixel) := by
  apply Hop.one
  have := first h
  have cases : v = 1 ∨ v = 4 ∨ v = 5 := by omega
  rcases cases with rfl|rfl|rfl <;> unfold destination <;>
    simp [table] <;>
    split <;> try split
  all_goals decide

theorem four_hop (h : Underground edge v ∨ Ground edge v) (on : v ≠ 0) :
    Hop 4 (destination v pixel) := by
  apply Hop.four
  have := fourth h
  have cases : v = 1 ∨ v = 5 ∨ v = 6 := by omega
  rcases cases with rfl|rfl|rfl <;> unfold destination <;>
    simp [table] <;>
    split <;> try split
  all_goals decide

/-- Charge only the net camera displacement beyond the initial 40
pixels. Even give away any movement in the final warp room. -/
def Late (ticks : Nat) :=
  ∃ edge v pixel, Underground edge v ∧ destination v pixel = 8 ∧
    Travel 640 (edge-40) ticks

theorem late (h : Late ticks) : 1316 ≤ ticks := by
  obtain ⟨edge,v,pixel,⟨n,few,e⟩,dest,travel⟩ := h
  have nontrivial : 1 < v := by
    by_cases small : v ≤ 1
    · have cases : v = 0 ∨ v = 1 := by omega
      rcases cases with rfl|rfl <;> simp [destination,table] at dest
      split at dest <;> try split at dest
      all_goals simp at dest
    omega
  have := values e few (by decide)
  have := travel_bound travel
  omega

end Speedrun.Warps.WarpEdges
#print axioms Speedrun.Warps.WarpEdges.one_hop
#print axioms Speedrun.Warps.WarpEdges.four_hop
#print axioms Speedrun.Warps.WarpEdges.late
