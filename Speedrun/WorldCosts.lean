import Speedrun.Runs

namespace Speedrun.Warps

/-- Net progress in 1/256 pixels. Entry offsets and teleport distances
are excluded. Waiting and losing ground are free choices. -/
def Travel (cap pixels ticks : Nat) : Prop :=
  ∃ x : Int, Runs (fun a b : Int => b - a ≤ cap) ticks 0 x ∧ (pixels : Int) * 256 ≤ x

theorem travel_bound (h : Travel cap pixels ticks) :
    pixels * 256 ≤ cap * ticks := by
  obtain ⟨x,run,goal⟩ := h
  have hx : x ≤ (cap : Int) * ticks := by
    clear goal
    generalize eq : (0:Int) = init at run
    induction run with
    | zero => simp; omega
    | tick _ step ih =>
      simp [Int.mul_add]
      have := ih eq
      omega
  rw [← Int.natCast_mul] at hx
  omega

/-- Geometry and timing assumptions for a stage. The fixed cost
excludes any movement counted in either distance. -/
structure Stage where
  land : Nat
  water : Nat
  fixed : Nat
  timer : Nat

def flag (pixels timer : Nat) : Stage := ⟨pixels,0,154+136,timer⟩

/-- The timer gets three free decrements on top of one per 24
movement frames, rounded up. This favours routes with subareas. -/
def Stage.allowed (s : Stage) (elapsed : Nat) :=
  ∃ land water drops : Nat, Travel 640 s.land land ∧ Travel 384 s.water water ∧
    drops ≤ (land + water + 23) / 24 + 3 ∧
    s.fixed + (land + water) + (s.timer - drops) ≤ elapsed

def Stage.floorTime (s : Stage) :=
  let n := (2*s.land+4)/5 + (2*s.water+2)/3
  s.fixed + n + (s.timer - ((n+23)/24 + 3))

theorem Stage.lower {s : Stage} (h : s.allowed n) : s.floorTime ≤ n := by
  obtain ⟨land,water,drops,a,b,limit,time⟩ := h
  have x := travel_bound a
  have y := travel_bound b
  have dist : (2*s.land+4)/5 + (2*s.water+2)/3 ≤ land + water :=
    Nat.add_le_add (by omega) (by omega)
  simp only [floorTime]
  omega

/-- A route pays for every listed stage. Uncharged worlds and any
unaccounted time may have arbitrary non-negative duration. -/
def Paid : List Stage → Nat → Prop
  | [], _ => True
  | s :: ss, n => ∃ a b, s.allowed a ∧ Paid ss b ∧ a + b ≤ n

def total (ss : List Stage) := (ss.map Stage.floorTime).sum

theorem paid_lower {ss : List Stage} (h : Paid ss n) : total ss ≤ n := by
  induction ss generalizing n with
  | nil => simp [total]
  | cons s ss ih =>
    obtain ⟨a,b,first,rest,budget⟩ := h
    exact Nat.le_trans (Nat.add_le_add (Stage.lower first) (ih rest)) budget

/-- Build a witness in the relaxation by running at the cap. -/
private theorem cruise (ok : pixels * 256 ≤ cap * n) : Travel cap pixels n := by
  refine ⟨(cap : Int) * n, ?_, by rw [← Int.natCast_mul]; omega⟩
  clear ok
  induction n with
  | zero => simp; exact .zero _
  | succ n ih =>
    refine .tick ih ?_
    simp [Int.mul_add]; omega

theorem paid_iff {ss : List Stage} : Paid ss n ↔ total ss ≤ n := by
  refine ⟨paid_lower,?_⟩
  induction ss generalizing n with
  | nil => exact fun _ => trivial
  | cons s ss ih =>
    intro h
    refine ⟨s.floorTime,total ss,?_,ih (Nat.le_refl _),h⟩
    let a := (2*s.land+4)/5
    let b := (2*s.water+2)/3
    exact ⟨a,b,(a+b+23)/24+3,cruise (by unfold a; omega),
      cruise (by unfold b; omega),Nat.le_refl _,Nat.le_refl _⟩

end Speedrun.Warps
#print axioms Speedrun.Warps.paid_iff
