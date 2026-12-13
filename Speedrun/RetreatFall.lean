import Speedrun.RetreatCount

namespace Speedrun.Warps.Skid

/-- Minimum descent in n updates, starting at speed w. -/
def fallTravel : Nat → Int → Int
  | 0, _ => 0
  | n+1, w => w + fallTravel n (min 1024 (w+96))

theorem fallTravel.bound {y u : Nat → Int} (gap : i+n ≤ j) (down : 0 ≤ w) (initial : w ≤ u i)
    (step : ∀ t, i ≤ t → t < j →
      y t + u t ≤ y (t+1) ∧ min 1024 (u t + 96) ≤ u (t+1)) :
    y i + fallTravel n w ≤ y j := by
  induction n generalizing i w with
  | zero =>
    rw [fallTravel]
    have mono : ∀ t, i ≤ t → t ≤ j → y i ≤ y t ∧ 0 ≤ u t := by
      intro t h
      induction h with
      | refl => intro; omega
      | @step t h ih =>
        intro hi
        have := ih (by omega)
        have := step t h hi
        rw [Nat.succ_eq_add_one]
        omega
    have := mono j gap (Nat.le_refl _)
    omega
  | succ n ih =>
    obtain ⟨move,speed⟩ := step i (Nat.le_refl _) (by omega)
    have := ih (by omega : i+1+n ≤ j) (by omega : 0 ≤ min 1024 (w+96))
      (by omega) (fun t l h ↦ step t (by omega) h)
    rw [fallTravel]
    omega

/-- A partition of a half-open interval into falling passes. A pass
can include gaps between resets. Each new pass may start with a
different vertical speed, including the result of a head collision. -/
inductive ResetPass (x v : Nat → Int) : Nat → Nat → Nat → Prop
  | short (time : b-l ≤ k) : ResetPass x v l b k
  | fall (probes : ∀ i j, l ≤ i → i+k ≤ j → j < b → LargeReset x v i → LargeReset x v j →
      ∃ (y u : Nat → Int) (w boundary : Int), 0 ≤ w ∧ w ≤ u i ∧
        boundary ≤ y i + fallTravel k w ∧ y j < boundary ∧
        ∀ t, i ≤ t → t < j →
          y t + u t ≤ y (t+1) ∧ min 1024 (u t + 96) ≤ u (t+1)) :
      ResetPass x v l b k
  | join (lo : l ≤ m) (hi : m ≤ b) (one : ResetPass x v l m p) (two : ResetPass x v m b q) :
      ResetPass x v l b (p+q)

theorem resetCount.append (x v : Nat → Int) (l p q : Nat) :
    resetCount x v l (p+q) = resetCount x v l p + resetCount x v (l+p) q := by
  induction q with
  | zero => simp [resetCount]
  | succ q ih =>
    rw [Nat.add_succ,resetCount,ih,resetCount]
    simp only [Nat.add_assoc]

theorem ResetPass.bound (pass : ResetPass x v l b k) :
    resetCount x v l (b-l) ≤ k := by
  induction pass with
  | @short b l k time =>
    apply Nat.le_trans _ time
    generalize b - l = n
    induction n with
    | zero => simp [resetCount]
    | succ n ih => rw [resetCount]; split <;> omega
  | @fall l k b probes =>
    apply Nat.le_of_not_gt
    intro tooMany
    obtain ⟨i,j,lo,gap,hi,first,last⟩ := resetCount.span (Nat.le_trans (by omega) tooMany)
    obtain ⟨y,u,w,boundary,down,speed,low,high,step⟩ :=
      probes i j lo (by omega) (by omega) first last
    have := fallTravel.bound (by omega : i+k ≤ j) down speed step
    omega
  | @join l m b p q lo hi one two left right =>
    rw [show b-l = m-l+(b-m) by omega,resetCount.append,show l+(m-l)=m by omega]
    omega

open Offsets

def RetreatPass (x v : Nat → Int) (l c : Nat) :=
  ∃ d p q, l ≤ d ∧ d < c ∧
    (BackMove x v d ∨ (v (d+1) ≤ 255 ∧ x (d+1)-x d ≤ -160)) ∧
    ResetPass x v l d p ∧ ResetPass x v (d+1) c q ∧
    (x c < 478*256 → p+q ≤ 8) ∧ (x c < 479*256 → p+q ≤ 9) ∧ p+q ≤ 10

theorem RetreatPass.excluded (steps : BurstSteps x v f (a+1) c) (start : v (a+1) ≤ 255)
    (time : c-(a+1) ≤ 15) (quiet : ¬ FastFour x v (a+1) c)
    (initial : x (a+1) ≤ 640*(a:Int)-7792) (right : x (a+1) < 469*256)
    (cost : 640*(c:Int)-x c ≤ 14480) (far : 477*256 ≤ x c)
    (budget : slip x a c ≤ 927)
    (deadline : a = 200 → c = 213 → x c < 478*256 → 640*(c:Int)-x c ≤ 14112)
    (pass : RetreatPass x v (a+1) c) : False := by
  obtain ⟨d,p,q,lo,hi,back,left,rightPass,eight,nine,ten⟩ := pass
  obtain ⟨stop,drop⟩ := back.elim (fun h ↦ ⟨h.1,h.retreat steps start time quiet budget lo hi⟩) id
  have := steps.splitCount start time quiet initial right cost far deadline lo hi stop drop
  have := left.bound
  have := rightPass.bound
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.ResetPass.bound
#print axioms Speedrun.Warps.Skid.RetreatPass.excluded
