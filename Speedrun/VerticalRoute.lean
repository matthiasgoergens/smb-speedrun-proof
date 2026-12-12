import Speedrun.PoleTail

namespace Speedrun.World11.Castle.Vertical

open Jump
open Speedrun.World11.Descent

/-- Packed Y and speed after background collision. The class only
matters during flight, to select the gravity bounds. -/
structure Sample where
  y : Int
  v : Int
  c : Class

/-- Permit arbitrary class selection at each launch. A high reset
includes landing on the stairs and otherwise unmodelled interactions
above the threshold. At the pole base a right-foot contact must
already have reached the column. -/
inductive Step (i : Nat) (s t : Sample) : Prop where
  | fly (same : t.c = s.c)
      (advance : Air (minimum s.c) s.y s.v t.y t.v)
      (accel : t.v ≤ s.v + gravity s.c 1)
  | jump (height : t.y ≤ 176*256 + launch t.c)
      (velocity : t.v ≤ launch t.c + gravity t.c 0)
  | high (height : t.y < top t.c)
  | floor (height : 176*256 ≤ t.y) (speed : 0 ≤ t.v)
  | base (x : Int) (approach : Approach (i+1) x)
      (near : -512 ≤ x) (height : t.y < 161*256) (speed : t.v ≤ 0)

def Rising (s : Sample) : Prop :=
  ∃ n, 0 < n ∧ n < checkpoint s.c ∧
    s.y ≤ 176*256 + (envelope s.c n).1 ∧ s.v ≤ (envelope s.c n).2

def Valid (i : Nat) (s : Sample) : Prop :=
  Safe s.c s.y s.v ∨ Rising s ∨ (176*256 ≤ s.y ∧ 0 ≤ s.v) ∨
  (233 ≤ i ∧ s.y < 161*256 ∧ (i = 233 → s.v ≤ 0))

theorem Valid.advance (prev : Valid i s) (edge : Step i s t) (early : i < 234) :
    Valid (i+1) t := by
  cases edge with
  | high height => exact .inl (safe_start height)
  | floor height speed => exact .inr (.inr (.inl ⟨height,speed⟩))
  | base x path near height speed =>
    have late : 233 ≤ i+1 := by
      apply Nat.le_of_not_gt
      intro e
      have := approach_bound path (by omega)
      omega
    exact .inr (.inr (.inr ⟨late,height,fun _ => speed⟩))
  | jump height velocity =>
    have long (c : Class) : 1 < checkpoint c := by cases c <;> decide
    exact .inr (.inl ⟨1,by decide,long _,by simpa [envelope] using height,velocity⟩)
  | fly same air accel =>
    rcases prev with safe | ⟨n,pos,short,y,v⟩ | ground | ⟨late,height,speed⟩
    · left; rw [same]; exact safe.advance air
    · have move := air.1
      have g : gravity s.c n = gravity s.c 1 := by
        cases s.c <;> simp [gravity, Nat.ne_of_gt pos]
      have y' : t.y ≤ 176*256 + (envelope s.c (n+1)).1 := by
        simp only [envelope]; omega
      have v' : t.v ≤ (envelope s.c (n+1)).2 := by
        simp only [envelope,g]; omega
      by_cases onTop : n+1 = checkpoint s.c
      · have bound (c : Class) : 176*256 + (envelope c (checkpoint c)).1 < top c := by
          cases c <;> decide
        rw [onTop] at y'
        left
        rw [same]
        exact safe_start (Int.lt_of_le_of_lt y' (bound _))
      · right; left
        unfold Rising
        rw [same]
        exact ⟨n+1,by omega,by omega,y',v'⟩
    · have g : 96 ≤ minimum s.c := by cases s.c <;> decide
      unfold Air at air
      exact .inr (.inr (.inl (by omega)))
    · have := air.1
      exact .inr (.inr (.inr (by omega)))

def Deep (s : Sample) : Prop := 165*256 ≤ s.y ∧ s.y < 176*256 ∧ 0 ≤ s.v

theorem Valid.speed (safe : Valid i s) (deep : Deep s) : 864 ≤ s.v := by
  unfold Deep at deep
  rcases safe with good | ⟨n,_,short,_,v⟩ | floor | base
  · exact good.speed deep.1
  · have neg (c : Class) : (List.range (checkpoint c)).all
        (fun i => decide ((envelope c i).2 < 0)) = true := by cases c <;> decide
    have := of_decide_eq_true (List.all_eq_true.mp (neg _) n (List.mem_range.mpr short))
    omega
  · omega
  · omega

theorem Step.deep (edge : Step i s t) (deep : Deep t) : TailStep i s.y s.v t.y t.v := by
  unfold Deep at deep
  cases edge with
  | fly same air accel =>
    have g : 96 ≤ minimum s.c := by cases s.c <;> decide
    unfold Air at air
    left; unfold Air; omega
  | high height =>
    have limit (c : Class) : top c ≤ 153*256 := by cases c <;> decide
    have := limit t.c
    omega
  | jump height velocity =>
    have neg (c : Class) : launch c + gravity c 0 < 0 := by cases c <;> decide
    have := neg t.c
    omega
  | floor => omega
  | base => omega

theorem no_four (path : Nat → Sample) (init : (path 0).y < 150*256)
    (steps : ∀ i < 237, Step i (path i) (path (i+1)))
    (deep : ∀ i, 234 ≤ i → i ≤ 237 → Deep (path i)) : False := by
  have ok (n : Nat) (early : n ≤ 234) : Valid n (path n) := by
    induction n with
    | zero =>
      have high (c : Class) : 150*256 ≤ top c := by cases c <;> decide
      exact .inl (safe_start (Int.lt_of_lt_of_le init (high _)))
    | succ n ih => exact (ih (by omega)).advance (steps n (by omega)) early
  have speed := (ok 234 (by decide)).speed (deep 234 (by decide) (by decide))
  exact leaves_band (fun i => (path i).y) (fun i => (path i).v) speed
    (fun i lo hi => (steps i hi).deep (deep _ (by omega) hi))
    (fun i lo hi => ⟨(deep i lo hi).1,(deep i lo hi).2.1⟩)

end Speedrun.World11.Castle.Vertical

namespace Speedrun.World11.Castle

/-- A full vertical trace from the pipe, or a short suffix when
only the last few states were retained. -/
inductive FallTrace (n k : Nat) : Prop where
  | full (path : Nat → Vertical.Sample) (init : (path 0).y < 150*256)
      (steps : ∀ i < n+k, Vertical.Step i (path i) (path (i+1)))
      (deep : ∀ i, n < i → i ≤ n+k → Vertical.Deep (path i))
  | late (y v : Nat → Int) (falling : 0 ≤ v 225)
      (steps : ∀ i, 225 ≤ i → i < n+k → TailStep i (y i) (v i) (y (i+1)) (v (i+1)))
      (deep : ∀ i, n < i → i ≤ n+k → 165*256 ≤ y i ∧ y i < 176*256)

def TailRoom (last : Nat) (h : History) : Prop :=
  ∃ n k delay rise start finish a b,
    Approach n start.x ∧ 32 ≤ n ∧ start.x < -512 ∧ Runs CappedFoot k start finish ∧
    Floor finish a ∧ Runs Floor delay a b ∧ TimedRise b h rise ∧
    n+k+1+delay+rise ≤ last ∧ FallTrace n k

theorem tail_no_improvement (route : Route.PipeRoute first bonus last walk load)
    (underground : 111 ≤ bonus) (room : TailRoom last h) (door : h.atDoor walk) :
    1942 ≤ load := by
  apply Nat.le_of_not_gt
  intro earlier
  obtain ⟨n,k,delay,rise,start,finish,a,b,approach,late,outside,feet,
    land,waits,grab,clock,trace⟩ := room
  have budget := long_fall_deadline route underground earlier door approach late
    outside feet land waits grab clock
  cases trace with
  | full path init steps deep =>
    exact Vertical.no_four path init (fun i hi => steps i (by omega))
      (fun i lo hi => deep i (by omega) (by omega))
  | late y v falling steps deep =>
    have speed := tail_speed y v falling (fun i lo hi => steps i lo (by omega))
      (deep 234 (by omega) (by omega)).1
    exact leaves_band y v speed (fun i lo hi => steps i (by omega) (by omega))
      (fun i lo hi => deep i (by omega) (by omega))

end Speedrun.World11.Castle

#print axioms Speedrun.World11.Castle.tail_no_improvement
