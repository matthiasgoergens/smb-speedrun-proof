import Speedrun.Retry

namespace Speedrun.Warps.Chronology
open Speedrun.Selector Speedrun.Warps.Continue WorldStore

/-- Elapsed frames already needed to reach first control. The
initial World 1 account starts at power-on. -/
def reserve (w : Nat) (past : List Nat) : Nat :=
  match w with
  | 2 | 3 | 5 | 6 | 7 => 3132
  | 4 => if past = [1] then 3979 else 6602
  | 8 => if past = [1,4] then 7931 else 9184
  | _ => 0

/-- Close an episode at first control of the receiving world.
On the direct prefix use the individual clock witnesses. Elsewhere
allow all of Worlds 2, 5, 6 and 3-1 for free. -/
def Leg (rom : ROM) (layout : WorldThree.Layout) (w : Nat) (past : List Nat)
    (dest frames losses : Nat) : Prop :=
  match w with
  | 1 => if dest = 4 then
      ∃ n, Retry.Schedule rom [.boot,.one,.tunnel] n losses ∧ 3+n ≤ frames
    else losses = 0 ∧ Pays 1 frames
  | 3 => losses = 0 ∧ WorldThree.Visit layout 74 frames
  | 4 => if past = [1] ∧ dest = 8 then
      ∃ n, Retry.Schedule rom [.four,.roof] n losses ∧ n ≤ frames
    else losses = 0 ∧ Paid (freeCastle 4) frames
  | 7 => losses = 0 ∧ Paid (bill 7) frames
  | _ => losses = 0

theorem advance (safe : Retry.Code rom) (markers : WorldThree.Valid layout)
    (root : w = 1 → past = []) (hop : Hop w dest) (leg : Leg rom layout w past dest frames k) :
    reserve dest (past ++ [w]) + 13*k ≤ reserve w past + frames := by
  cases hop with
  | one h =>
    rw [root rfl] at leg ⊢
    simp only [Leg] at leg
    split at leg
    · subst dest
      obtain ⟨n,path,time⟩ := leg
      have price : 3976 + 13*k ≤ n := Retry.bound safe path
      simp [reserve]
      omega
    obtain ⟨rfl,pay⟩ := leg
    have price : 3132 ≤ frames := by
      rcases pay with p | ⟨_,p⟩
      · exact paid_lower p
      · exact Nat.le_trans (by decide +kernel) (paid_lower p)
    simp at h
    rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [reserve] <;> omega
  | three =>
    obtain ⟨rfl,visit⟩ := leg
    have := WorldThree.visit_bound markers visit
    simp [reserve]
    split <;> omega
  | four h =>
    simp only [Leg] at leg
    split at leg
    · rename_i direct
      obtain ⟨rfl,rfl⟩ := direct
      obtain ⟨n,path,time⟩ := leg
      have price : 3952 + 13*k ≤ n := Retry.bound safe path
      simp [reserve]
      omega
    rename_i off
    obtain ⟨rfl,p⟩ := leg
    have price : 2582 ≤ frames := paid_lower p
    simp at h
    by_cases same : past = [1] <;>
      rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [reserve,same] at off ⊢ <;> first | omega | split <;> omega
  | seven =>
    obtain ⟨rfl,p⟩ := leg
    have price : 6632 ≤ frames := paid_lower p
    simp [reserve]
    split <;> omega
  | _ => simp [Leg] at leg; simp [reserve,leg]


/-- World 8 receives a coarse clock after a detour. Count three
entry cards from 8-2 through 8-4, then the final castle. -/
def Last (rom : ROM) (castle : Nat → Prop) (past : List Nat) (frames k : Nat) :=
  ∃ n last, castle last ∧
    if past = [1,4] then
      ∃ j t wait losses, Retry.Schedule rom [.eight,.bullet,.hammer] n j ∧
        Retry.Attempts rom 8 4 40 40 t wait losses ∧
        n+t+wait+last ≤ frames ∧ k = j+losses
    else Paid (freeCastle 8) n ∧ n+last ≤ frames ∧ k = 0

theorem finish (safe : Retry.Code rom) (lower : ∀ t, castle t → 2644 ≤ t)
    (leg : Last rom castle past frames k) :
    (if past = [1,4] then 17865 else 18372) + 13*k ≤ reserve 8 past + frames := by
  obtain ⟨n,last,path,price⟩ := leg
  have := lower last path
  simp only [reserve]
  split at price <;> rename_i route <;> simp only [route,↓reduceIte]
  · obtain ⟨j,t,wait,losses,schedule,attempts,time,rfl⟩ := price
    have base : 7290 + 13*j ≤ n := Retry.bound safe schedule
    have := Retry.progress safe .castle attempts
    omega
  obtain ⟨pay,time,rfl⟩ := price
  have base : 6544 ≤ n := paid_lower pay
  omega

end Speedrun.Warps.Chronology
