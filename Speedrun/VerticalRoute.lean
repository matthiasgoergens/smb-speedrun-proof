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

/-- A velocity that can reach zero by tick 225 with the weakest
upward-phase gravity, then 864 by tick 234 at fall gravity. -/
def recovery (i : Nat) : Int :=
  if i ≤ 225 then 30*((i : Int)-225) else 96*((i : Int)-225)

/-- Permit arbitrary class selection at each launch. A high reset
includes landing on the stairs and otherwise unmodelled interactions
above the threshold. At the pole base a right-foot contact must
already have reached the column. -/
inductive Step (i : Nat) (s t : Sample) : Prop where
  | fly (same : t.c = s.c)
      (advance : Air (minimum s.c) s.y s.v t.y t.v)
      (accel : t.v ≤ s.v + gravity s.c 1)
      (rise : s.v < 0 → s.v+30 ≤ t.v)
  | recover (early : i < 225) (speed : recovery (i+1) ≤ t.v)
  | jump (height : t.y ≤ 176*256 + launch t.c)
      (velocity : t.v ≤ launch t.c + gravity t.c 0)
  | high (height : t.y < top t.c)
  | floor (height : 176*256 ≤ t.y) (speed : 0 ≤ t.v)
  | base (x : Int) (approach : Approach (i+1) x)
      (near : -512 ≤ x) (height : t.y < 161*256) (speed : t.v ≤ 0)

/-- The earliest possible base tick from the approach bound is
also attainable in the projection. Follow the opening acceleration
then slow down for the last move and permit waiting. -/
theorem base_witness (late : 233 ≤ n) : Approach n (-512) := by
  let path := fun i => if i < 233 then Dash.witness i else (⟨148480,0,.right⟩ : Dash.Sample)
  refine ⟨path,by unfold path; decide,by unfold path; decide,?_,?_⟩
  · intro i _
    by_cases early : i < 232
    · simp only [path, ite_eq_left (show i < 233 by omega), ite_eq_left (show i+1 < 233 by omega)]
      exact Dash.witness_steps i (by omega)
    by_cases eq : i = 232
    · subst i; unfold path; decide
    simp [path,Dash.Step,show ¬ i < 32 by omega,show ¬ i < 233 by omega,show ¬ i+1 < 233 by omega]
  · simp [path,Nat.not_lt.mpr late]

/-- Executable sufficient conditions for the vertical projection. -/
def Local (i : Nat) (s t : Sample) : Prop :=
  (t.c = s.c ∧ Air (minimum s.c) s.y s.v t.y t.v ∧
    t.v ≤ s.v + gravity s.c 1 ∧ (s.v < 0 → s.v+30 ≤ t.v)) ∨
  (t.y ≤ 176*256 + launch t.c ∧ t.v ≤ launch t.c + gravity t.c 0) ∨
  t.y < top t.c ∨ (176*256 ≤ t.y ∧ 0 ≤ t.v) ∨ (i < 225 ∧ recovery (i+1) ≤ t.v) ∨
  (233 ≤ i+1 ∧ t.y < 161*256 ∧ t.v ≤ 0)

instance (i : Nat) (s t : Sample) : Decidable (Local i s t) := by
  unfold Local Air
  infer_instance

theorem local_step (ok : Local i s t) : Step i s t := by
  rcases ok with ⟨a,b,c,d⟩ | ⟨a,b⟩ | a | ⟨a,b⟩ | ⟨a,b⟩ | ⟨a,b,c⟩
  · exact .fly a b c d
  · exact .jump a b
  · exact .high a
  · exact .floor a b
  · exact .recover a b
  · exact .base _ (base_witness a) (by decide) b c

def Rising (s : Sample) : Prop :=
  ∃ n, 0 < n ∧ n < checkpoint s.c ∧
    s.y ≤ 176*256 + (envelope s.c n).1 ∧ s.v ≤ (envelope s.c n).2

def Valid (i : Nat) (s : Sample) : Prop :=
  Safe s.c s.y s.v ∨ Rising s ∨ recovery i ≤ s.v ∨ (176*256 ≤ s.y ∧ 0 ≤ s.v) ∨
  (233 ≤ i ∧ s.y < 161*256 ∧ (i = 233 → s.v ≤ 0))

theorem Valid.advance (prev : Valid i s) (edge : Step i s t) (early : i < 234) :
    Valid (i+1) t := by
  cases edge with
  | high height => exact .inl (safe_start height)
  | recover _ speed => exact .inr (.inr (.inl speed))
  | floor height speed => exact .inr (.inr (.inr (.inl ⟨height,speed⟩)))
  | base x path near height speed =>
    have late : 233 ≤ i+1 := by
      apply Nat.le_of_not_gt
      intro e
      have := approach_bound path (by omega)
      omega
    exact .inr (.inr (.inr (.inr ⟨late,height,fun _ => speed⟩)))
  | jump height velocity =>
    have long (c : Class) : 1 < checkpoint c := by cases c <;> decide
    exact .inr (.inl ⟨1,by decide,long _,by simpa [envelope] using height,velocity⟩)
  | fly same air accel rise =>
    rcases prev with safe | ⟨n,pos,short,y,v⟩ | recoveryBound | ground | ⟨late,height,speed⟩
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
      refine .inr (.inr (.inl ?_))
      unfold recovery at recoveryBound ⊢
      split at recoveryBound <;> split <;> omega
    · have g : 96 ≤ minimum s.c := by cases s.c <;> decide
      unfold Air at air
      exact .inr (.inr (.inr (.inl (by omega))))
    · have := air.1
      exact .inr (.inr (.inr (.inr (by omega))))

def Deep (s : Sample) : Prop := 165*256 ≤ s.y ∧ s.y < 176*256 ∧ 0 ≤ s.v

theorem Valid.speed (safe : Valid 234 s) (deep : Deep s) : 864 ≤ s.v := by
  unfold Deep at deep
  rcases safe with good | ⟨n,_,short,_,v⟩ | bound | floor | base
  · exact good.speed deep.1
  · have neg (c : Class) : (List.range (checkpoint c)).all
        (fun i => decide ((envelope c i).2 < 0)) = true := by cases c <;> decide
    have := of_decide_eq_true (List.all_eq_true.mp (neg _) n (List.mem_range.mpr short))
    omega
  · exact bound
  · omega
  · omega

theorem Step.deep (edge : Step i s t) (late : 234 ≤ i) (deep : Deep t) :
    TailStep i s.y s.v t.y t.v := by
  unfold Deep at deep
  cases edge with
  | recover => omega
  | fly same air accel _ =>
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
    (fun i lo hi => (steps i hi).deep lo (deep _ (by omega) hi))
    (fun i lo hi => ⟨(deep i lo hi).1,(deep i lo hi).2.1⟩)

end Speedrun.World11.Castle.Vertical

namespace Speedrun.World11.Castle

/-- An arbitrary prior trajectory can be discarded at a sample
whose remaining distance exceeds even the running cap. Measure
the pole before the snap to X = 3161. -/
def Behind (tick : Nat) (x : Int) : Prop :=
  x + 640*((241-tick : Nat) : Int) < 3158*256

instance (tick : Nat) (x : Int) : Decidable (Behind tick x) := by
  unfold Behind
  infer_instance

def LateArrival (last : Nat) : Prop :=
  ∃ tick x moves goal, Behind tick x ∧
    Runs (fun a b : Int => b ≤ a+640) moves x goal ∧
    3158*256 ≤ goal ∧ tick + moves ≤ last

theorem behind_no_improvement {h : History} (route : Route.PipeRoute first bonus last walk load)
    (underground : 111 ≤ bonus) (late : LateArrival last) (door : h.atDoor walk) :
    1942 ≤ load := by
  apply Nat.le_of_not_gt
  intro earlier
  obtain ⟨tick,x,moves,goal,behind,steps,zone,clock⟩ := late
  have dist : goal ≤ x + 640*(moves : Int) := by
    clear zone clock
    induction steps with
    | zero => simp
    | tick _ step ih => have := ih behind; omega
  have limit := improvement_cases h route earlier underground door
  unfold Behind at behind
  omega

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
