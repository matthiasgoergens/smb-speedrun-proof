import Speedrun.JumpFlight

namespace Speedrun.Warps.Skid
open World11.Descent World11.Jump

/-- With fast gravity, speeds above four pixels are transient.
Track the furthest displacement after such a move and both states
that can advance six pixels with a suitable fractional launch. -/
private def limit (hold age : Nat) (s : Flight) : Prop :=
  (1024 < s.v → s.y + s.v ≤ -2568) ∧
  (1280 < s.v → s.v = 1288 ∧
    (hold = 3 ∧ age = 20 ∧ s.y = -3856 ∨
     hold = 21 ∧ age = 33 ∧ s.y = -14256))

private instance (h n : Nat) (s : Flight) : Decidable (limit h n s) := by
  unfold limit
  infer_instance

private def scan (h n : Nat) (s : Flight) : Nat → Bool
  | 0 => false
  | k+1 => s.v == 1024 || (decide (limit h n s) && scan h (n+1) (step .fast s) k)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 4000000 in
private theorem checked :
    (List.range 32).all (fun i ↦ scan (i+1) 0 (init .fast 0 (i+1)) 60) = true := by
  decide +kernel

private theorem sound (ok : scan h n (flight .fast 0 h n) k = true)
    (later : n ≤ m) : limit h m (flight .fast 0 h m) := by
  induction k generalizing n with
  | zero => contradiction
  | succ k ih =>
    simp only [scan,Bool.or_eq_true,beq_iff_eq,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases ok with stop | ⟨now,more⟩
    · have terminal : (flight .fast 0 h m).v = 1024 := by
        clear ih
        induction later with
        | refl => exact stop
        | step _ ih => simp [flight,step,ih,gravity]
      unfold limit
      omega
    rcases Nat.eq_or_lt_of_le later with rfl|lt
    · exact now
    exact ih (n := n+1) more lt

theorem fastFloor (lo : 1 ≤ h) (hi : h ≤ 32) (n : Nat) :
    let s := flight .fast 0 h n
    (1024 < s.v → s.y + s.v ≤ -2568) ∧
    (1280 < s.v → s.v = 1288 ∧
      (h = 3 ∧ n = 20 ∧ s.y = -3856 ∨ h = 21 ∧ n = 33 ∧ s.y = -14256)) := by
  have ok := List.all_eq_true.mp checked (h-1) (List.mem_range.mpr (by omega))
  rw [show h-1+1 = h by omega] at ok
  exact sound ok (Nat.zero_le n)

theorem slowFloor (other : c ≠ .fast) (h n : Nat) :
    (flight c 0 h n).v < 1152 := by
  induction n with
  | zero => cases c <;> simp [flight,init,launch]
  | succ n ih =>
    rw [flight]
    cases c <;> try contradiction
    all_goals simp only [step,gravity] <;> repeat' split <;> omega

/-- Exact launch windows for a six-pixel crossing from above the
floor. Positions are packed in units of 1/256 pixel. -/
theorem floorWindows (lo : 1 ≤ h) (hi : h ≤ 32) (n : Nat) (origin : Int) :
    let s := flight c 0 h n
    origin + s.y < 176*256 → 181*256 ≤ origin + s.y + s.v →
    c = .fast ∧
      ((h = 3 ∧ n = 20 ∧ 191*256+8 ≤ origin ∧ origin ≤ 191*256+15) ∨
       (h = 21 ∧ n = 33 ∧ 231*256+168 ≤ origin ∧ origin ≤ 231*256+175)) := by
  dsimp only
  intro above below
  by_cases quick : c = .fast
  · subst c
    have := (fastFloor lo hi n).2 (by omega)
    exact ⟨rfl,by omega⟩
  have := slowFloor quick h n
  omega

/-- Both windows really cross in the free flight model. -/
theorem windowExamples :
    let a := flight .fast 0 3 20
    let b := flight .fast 0 21 33
    191*256+8+a.y = 175*256+248 ∧ 231*256+168+b.y = 175*256+248 ∧
      a.v = 1288 ∧ b.v = 1288 := by decide +kernel

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.floorWindows
#print axioms Speedrun.Warps.Skid.windowExamples
#print axioms Speedrun.Warps.Skid.fastFloor
#print axioms Speedrun.Warps.Skid.slowFloor
