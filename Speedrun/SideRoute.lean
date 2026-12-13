import Speedrun.BackgroundCap

namespace Speedrun.Warps.Skid.Side
open Selector Background

/-- A prefix inside the collision routine and its helpers. Calls may
return early. Stop before the wall call, coin or climbing exit, or
when the decrement and branch end the loop. -/
def gate (rom : ROM) (p : Nat) (m : RAM) :=
  p ≠ 0xddff ∧ p ≠ 0xde05 ∧ p ≠ 0xde2e ∧ (p = 0xdd97 → ∃ s : CPU, s.ram = m ∧
    execute rom .rts (fun _ ↦ true) 4 p s 0 [] = false)

inductive Route (rom : ROM) : Nat → RAM → RAM → Prop where
  | done : Route rom p m m
  | pass : gate rom p m → decode rom p = .edges xs → (.pass,q) ∈ xs →
      Route rom q m z → Route rom p m z
  | store : gate rom p m → decode rom p = .edges xs → (.store a,q) ∈ xs →
      Route rom q (write m (a%2048) b) z → Route rom p m z
  | call : gate rom p m → decode rom p = .edges xs → (.call a,q) ∈ xs →
      Route rom a m n → Route rom q n z → Route rom p m z

def edge (pcs : List Nat) (e : Event × Nat) :=
  pcs.contains e.2 && match e.1 with
    | .pass => true
    | .store a => a%2048 != 0
    | .call a => pcs.contains a
    | .transfer _ => false

def safe (rom : ROM) (pcs : List Nat) (p : Nat) :=
  [0xddff,0xdd97,0xde05,0xde2e].contains p || match decode rom p with
    | .edges xs => xs.all (edge pcs)
    | .ret => true
    | .unknown => false

def Code (rom : ROM) :=
  (∃ pcs : List Nat, 0xdd66 ∈ pcs ∧ pcs.all (safe rom pcs) = true) ∧
  ∀ s : CPU, execute rom .rts (fun _ ↦ true) 4 0xdd97 (s.store 0 1) 0 [] = true

theorem keep (code : Code rom) (route : Route rom 0xdd66 m n) (one : m 0 = 1) :
    n 0 = 1 := by
  obtain ⟨⟨pcs,start,checked⟩,stop⟩ := code
  have next {p xs e q} {r : RAM} (mem : p ∈ pcs) (dir : r 0 = (1 : Byte)) (g : gate rom p r)
      (d : decode rom p = .edges xs) (h : (e,q) ∈ xs) : edge pcs (e,q) = true := by
    obtain ⟨c,a,b,ret⟩ := g
    have ne : p ≠ 0xdd97 := by
      rintro rfl
      obtain ⟨s,rfl,fail⟩ := ret rfl
      have same : s.store 0 1 = s := by
        have eq : (fun i ↦ if i = 0 then (1 : Byte) else s.ram i) = s.ram := by
          funext i
          split <;> simp_all
        unfold CPU.store
        rw [eq]
      have := stop s
      rw [same,fail] at this
      contradiction
    have ok := List.all_eq_true.mp checked p mem
    simp [safe,d,c,a,b,ne] at ok
    exact ok _ _ h
  suffices ∀ p r t, Route rom p r t → p ∈ pcs → r 0 = 1 → t 0 = 1 from
    this _ _ _ route start one
  intro p r t path
  induction path with
  | done => exact fun _ h ↦ h
  | pass g d h _ ih =>
    intro mem dir
    have ok := next mem dir g d h
    simp [edge] at ok
    exact ih ok dir
  | store g d h _ ih =>
    intro mem dir
    have ok := next mem dir g d h
    simp [edge] at ok
    exact ih ok.1 (by simp [write,Ne.symm ok.2,dir])
  | call g d h _ _ sub tail =>
    intro mem dir
    have ok := next mem dir g d h
    simp [edge] at ok
    exact tail ok.1 (sub ok.2 dir)

end Speedrun.Warps.Skid.Side
