import Std

namespace Speedrun.Warps.Coast

inductive Arc where
  | walk | medium | run
  deriving DecidableEq, Repr

def gravity : Arc → Int × Int
  | .walk => (32,112)
  | .medium => (30,96)
  | .run => (40,144)

structure Flight where
  y : Int
  v : Int
  hold : Nat

def launch (arc : Arc) (hold : Nat) : Flight :=
  ⟨128*256, if arc = .run then -1280 else -1024, hold⟩

def step (arc : Arc) (s : Flight) : Flight :=
  let g := gravity arc
  let w := s.v + (if s.hold > 0 ∧ s.v < 0 then g.1 else g.2)
  ⟨s.y+s.v,if 1024 ≤ w ∧ 128 ≤ w % 256 then 1024 else w,s.hold-1⟩

def after (arc : Arc) (s : Flight) : Nat → Flight
  | 0 => s
  | i+1 => step arc (after arc s i)

def atTick (a : Arc) (h t : Nat) := after a (launch a h) t

/-- Check the first two critical ticks after the effective hold.
After crossing below the axe the uninterrupted arc cannot return. -/
def check (a : Arc) (h : Nat) : Bool :=
  let s := atTick a h (h+22)
  let t := step a s
  decide ((s.y < 112*256 → a = .run ∧ h = 22) ∧ 112*256 ≤ t.y ∧ 0 ≤ t.v)

set_option maxRecDepth 4096 in
private theorem table :
    (List.range 35).all (fun i => check .walk (i+1) && check .medium (i+1) &&
      check .run (i+1)) = true := by decide +kernel

theorem thresholds (a : Arc) (lo : 1 ≤ h) (hi : h ≤ 35) :
    ((atTick a h (h+22)).y < 112*256 → a = .run ∧ h = 22) ∧
    112*256 ≤ (atTick a h (h+23)).y ∧ 0 ≤ (atTick a h (h+23)).v := by
  have ok := List.all_eq_true.mp table (h-1) (List.mem_range.mpr (by omega))
  rw [show h-1+1 = h by omega] at ok
  simp only [Bool.and_eq_true] at ok
  have e : check a h = true := by cases a <;> simp [ok]
  exact of_decide_eq_true e

theorem below (a : Arc) (s : Flight) (k n : Nat) (le : k ≤ n)
    (y : 112*256 ≤ (after a s k).y) (v : 0 ≤ (after a s k).v) :
    112*256 ≤ (after a s n).y ∧ 0 ≤ (after a s n).v := by
  induction le with
  | refl => exact ⟨y,v⟩
  | @step j _ ih =>
    rw [after]
    have g : 0 ≤ (gravity a).2 := by cases a <;> decide
    simp only [step]
    split <;> split <;> omega

private theorem holds (a : Arc) (h i : Nat) :
    (atTick a h i).hold = h-i := by
  unfold atTick
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [after]
    simp only [step,ih]
    omega

/-- The slowest rise has ended by update 35. Holding longer
cannot change the vertical trajectory. -/
theorem saturated (a : Arc) (hi : 35 ≤ h) (i : Nat) :
    (atTick a h i).y = (atTick a 35 i).y ∧ (atTick a h i).v = (atTick a 35 i).v := by
  have falling (j : Nat) (late : 35 ≤ j) : 0 ≤ (atTick a 35 j).v := by
    induction late with
    | refl => cases a <;> decide +kernel
    | @step k _ ih =>
      change 0 ≤ (step a (atTick a 35 k)).v
      have g : 0 ≤ (gravity a).2 := by cases a <;> decide
      simp only [step]
      split <;> split <;> omega
  induction i with
  | zero => exact ⟨rfl,rfl⟩
  | succ i ih =>
    have same : ((atTick a h i).hold > 0 ∧ (atTick a h i).v < 0) ↔
        ((atTick a 35 i).hold > 0 ∧ (atTick a 35 i).v < 0) := by
      rw [holds,holds,ih.2]
      by_cases late : 35 ≤ i
      · have := falling i late
        omega
      omega
    change (step a (atTick a h i)).y = (step a (atTick a 35 i)).y ∧
      (step a (atTick a h i)).v = (step a (atTick a 35 i)).v
    rw [ih.2] at same
    simp only [step, same, ih.1, ih.2, eq_self, and_self]

/-- h counts the initial uninterrupted A hold. A held beyond the
apex and any later presses can only delay the last active input. -/
structure Jump (last axe : Nat) (a : Arc) (h n : Nat) : Prop where
  positive : 1 ≤ h
  time : n ≤ axe
  input : axe + h ≤ last + n
  hit : 96*256 ≤ (atTick a h n).y ∧ (atTick a h n).y < 112*256

theorem cutoff (j : Jump last axe a h n) :
    axe ≤ last+22 ∧ (axe = last+22 → a = .run ∧ h = 22 ∧ n = 44) := by
  obtain ⟨lo,_,time,_,hit⟩ := j
  by_cases hi : h ≤ 35
  case neg =>
    have bound := thresholds a (h := 35) (by decide) (by decide)
    rw [(saturated a (show 35 ≤ h by omega) n).1] at hit
    have short : n < 35+23 := by
      by_cases le : 35+23 ≤ n
      · exact False.elim (Int.not_le.mpr hit
          (below a (launch a 35) _ n le bound.2.1 bound.2.2).1)
      omega
    exact ⟨by omega,fun e => by omega⟩
  obtain ⟨key,y,v⟩ := thresholds a lo hi
  have lt : n < h+23 := by
    by_cases k : h+23 ≤ n
    · exact False.elim (Int.not_le.mpr hit (below a (launch a h) _ n k y v).1)
    omega
  refine ⟨by omega,fun e => ?_⟩
  rw [show n = h+22 by omega] at hit
  obtain ⟨rfl,rfl⟩ := key hit
  exact ⟨rfl,rfl,by omega⟩

end Speedrun.Warps.Coast
#print axioms Speedrun.Warps.Coast.cutoff
