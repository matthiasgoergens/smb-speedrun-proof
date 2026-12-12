import Speedrun.ObjectPage

namespace Speedrun.Warps.RewindPage

/-- After consuming the loop marker, count pairs passed and
record the live pages of visits on parser page 15. Keep both the page before preparing the current pair
and the live page after any rereads. Occupied slots need no step. -/
inductive Tail (inc : Nat → Nat) (rule : Nat → Nat → Nat → Bool → Prop)
    (base : Nat) : Nat → Nat → Nat → List Nat → Prop where
  | start : Tail inc rule base 0 base base []
  | hold (prev : Tail inc rule base i p q n) (screen : Nat) (early : screen ≤ 15)
      (visit : rule i (p + inc i) screen false) :
      Tail inc rule base i p (p + inc i) (if screen = 15 then (p + inc i)::n else n)
  | pass (prev : Tail inc rule base i p q n) (screen : Nat) (early : screen ≤ 15)
      (visit : rule i (p + inc i) screen true) :
      Tail inc rule base (i+1) (p + inc i) (p + inc i) (if screen = 15 then (p + inc i)::n else n)

structure Rules (inc : Nat → Nat) (rule : Nat → Nat → Nat → Bool → Prop) : Prop where
  small : ∀ i, inc i ≤ 1
  first : inc 2 = 1
  second : inc 3 = 1
  hold : ∀ i q s, rule i q s false → s ≤ q
  pass : ∀ i q s, rule i q s true → q ≤ s

theorem invariant (code : Rules inc rule) (lo : 13 ≤ base) (hi : base ≤ 15)
    (path : Tail inc rule base i p q n) :
    13 ≤ p ∧ p ≤ 15 ∧ p ≤ q ∧ q ≤ p + inc i ∧
    (3 ≤ i → 14 ≤ p) ∧ (4 ≤ i → 15 ≤ p) ∧ (q < 15 → n.length ≤ i) ∧ (∀ a ∈ n, a ≤ q) := by
  induction path with
  | start => simp; omega
  | @hold i p q n prev screen early visit ih =>
    have := code.hold _ _ _ visit
    split <;> simp <;> grind
  | @pass i p q n prev screen early visit ih =>
    have := code.pass _ _ _ visit
    have bump : i = 2 ∨ i = 3 → inc i = 1 := by
      rintro (rfl|rfl)
      · exact code.first
      exact code.second
    split <;> simp <;> grind

theorem bounds (code : Rules inc rule) (lo : 13 ≤ base) (hi : base ≤ 15)
    (path : Tail inc rule base i p q n) (enough : 4 ≤ n.length ∨ ∃ a ∈ n, 15 ≤ a) :
    15 ≤ q ∧ q ≤ 16 := by
  have facts := invariant code lo hi path
  have := code.small i
  rcases enough with count|⟨a,mem,large⟩
  · omega
  grind

end Speedrun.Warps.RewindPage
#print axioms Speedrun.Warps.RewindPage.bounds
