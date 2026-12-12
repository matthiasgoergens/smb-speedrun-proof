import Speedrun.CastleRuns

namespace Speedrun.Warps.Raised
open World11 World11.Accel

/-- A departure followed by n airborne moves ending at a landing.
Use pre-snap velocity on the last move. A walk-off needs an empty
right foot, an aligned floor no higher than the pipe, and no
upward displacement. The last floor test allows five pixels. -/
inductive Departure (missing : Prop) (accept : Int → Prop) (n : Nat) : Prop where
  | jump (c : Jump.Class) (v : Nat → Int)
      (start : v 0 = Jump.launch c)
      (update : ∀ i < n, v (i+1) ≤ v i + Jump.gravity c i)
      (landing : accept (v n)) : Departure missing accept n
  | fall (y endY : Int) (level : 64 ≤ y) (aligned : y % 16 = 0)
      (gap : y = 64 → missing)
      (down : y ≤ endY) (lip : endY < 69) : Departure missing accept n

theorem Departure.map (h : Departure missing accept n) (f : missing → other)
    (g : ∀ v, accept v → valid v) : Departure other valid n := by
  cases h with
  | jump c v start update landing => exact .jump c v start update (g _ landing)
  | fall y endY level aligned gap down lip =>
    exact .fall y endY level aligned (fun eq => f (gap eq)) down lip

def gapAt (x : Int) := (x/256+12)/16 ≠ 152

theorem supported (dep : Departure (gapAt x) (0 ≤ ·) n) (late : n ≤ 3)
    (lo : 2420*256 ≤ x) (hi : x < 2436*256) : False := by
  cases dep with
  | fall y endY level aligned gap down lip =>
    exact gap (by omega) (by omega)
  | jump c v start update landing =>
    have launch : v 0 ≤ -1024 := by rw [start]; cases c <;> decide
    have bound : v n ≤ v 0 + 144*(n : Int) := by
      clear late landing
      induction n with
      | zero => simp
      | succ k ih =>
        have := ih (fun i h => update i (by omega))
        have := update k (by omega)
        have grav : Jump.gravity c k ≤ 144 := by
          cases c <;> simp [Jump.gravity] <;> split <;> omega
        omega
    omega

/-- Count moves from the fifth side check. State.air records the
movement routine that produced that state, including landing moves.
At a candidate tick-20 entry only the last three possible fast departures
matter. A single uninterrupted jump needs no vertical information. -/
def LandedWith (gap accept : Int → Prop) (p : Nat → State) :=
  ∀ i, 12 ≤ i → i < 15 → (p i).air = false → 6400 ≤ (p i).v →
    (∀ k, i < k → k ≤ 15 → (p k).air = true) → Departure (gap (p i).x) accept (15-i)

abbrev Landed := LandedWith gapAt (0 ≤ ·)

def Moves (p : Nat → State) (buttons : Nat → Fin 4) (n : Nat) :=
  ∀ i < n, ∃ u a pace, Rule 22 (p i) (p (i+1)) (buttons i) u a pace

/-- Ordinary horizontal movement can supply every Rule without
a separate acceleration envelope. Grounding and launch decisions
are inputs to the horizontal model. -/
theorem of_frames (f : Nat → Frame) (input : Nat → Input)
    (ready : (f 0).Ready)
    (updates : ∀ i < n, f (i+1) = (f i).next (input i)) :
    Moves (fun i => (f i).project) (fun i => (input i).mask) n := by
  have valid (i : Nat) (le : i ≤ n) : (f i).Ready := by
    induction i with
    | zero => exact ready
    | succ i ih =>
      rw [updates i (by omega)]
      exact Frame.ready_next _ _ (ih (by omega))
  intro i hi
  dsimp only
  rw [updates i hi]
  exact ⟨_,_,_,Frame.rule _ _ 22 (valid i (by omega)) (by omega)⟩

variable {p : Nat → State} {buttons : Nat → Fin 4}

private theorem ordinary (steps : Moves p buttons 15) (i : Nat) (h : i < 14) :
    Step i (p i) (p (i+1)) := by
  obtain ⟨_,_,_,r⟩ := steps i (by omega)
  exact of_rule r (by omega)

private theorem limits (start : Start (p 0)) (steps : Moves p buttons 15) (i : Nat)
    (late : 11 ≤ i) (early : i ≤ 14) :
    (p i).x < 2436*256 ∧ (p i).v ≤ 7083 ∧ (i = 11 → (p i).v < 6400) := by
  have path := fun k (h : k < i) => ordinary steps k (by omega)
  obtain ⟨b,mem,_,v,_⟩ := reach p start path (by omega)
  refine ⟨bound p start path (by omega),?_⟩
  have idx : i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 := by omega
  rcases idx with rfl|rfl|rfl|rfl <;> simp [frontier] at mem <;>
    rcases mem with rfl|rfl|rfl|rfl|rfl <;> simp at v ⊢ <;> omega

private theorem lowAir (r : Rule 22 s t m u a pace) (air : t.air = true)
    (low : s.v < 6400) : t.v < 6400 := by
  have h := speed (last := true) r (fun _ => .inr ⟨air,low⟩)
  simp [cap] at h
  omega

theorem finish (start : Start (p 0)) (steps : Moves p buttons 15)
    (land : Landed p) (down : (p 15).air = false → (buttons 14).val = 0)
    (near : 2428*256 ≤ (p 15).x) :
    Finish (p 14) (p 15) (buttons 14) := by
  cases a15 : (p 15).air with
  | false => exact .inl ⟨a15,down a15⟩
  | true =>
    have move (i : Nat) (lo : 12 ≤ i) (hi : i < 15) :
        (p (i+1)).x ≤ (p i).x + 640 := by
      obtain ⟨_,_,_,r⟩ := steps i hi
      have := (limits start steps i (by omega) (by omega)).2.1
      have := r.gain.1
      have := r.reset
      have := r.size
      have := r.position
      omega
    have m12 := move 12 (by decide) (by decide)
    have m13 := move 13 (by decide) (by decide)
    have m14 := move 14 (by decide) (by decide)
    simp only [Nat.reduceAdd] at m12 m13 m14
    have slow (i : Nat) (lo : 11 ≤ i) (hi : i < 15)
        (tail : ∀ k, i < k → k ≤ 15 → (p k).air = true) : (p i).v < 6400 := by
      induction i with
      | zero => omega
      | succ i ih =>
        by_cases first : i+1 = 11
        · exact (limits start steps _ lo (by omega)).2.2 first
        cases h : (p (i+1)).air with
        | true =>
          obtain ⟨_,_,_,r⟩ := steps i (by omega)
          apply lowAir r h
          apply ih (by omega) (by omega)
          intro k hk le
          by_cases eq : k = i+1
          · exact eq.symm ▸ h
          exact tail k (by omega) le
        | false =>
          apply Int.lt_of_not_ge
          intro fast
          have pos : 2420*256 ≤ (p (i+1)).x := by
            have idx : i+1 = 12 ∨ i+1 = 13 ∨ i+1 = 14 := by omega
            rcases idx with e|e|e <;> rw [e] <;> omega
          exact supported (land _ (by omega) hi h fast tail) (by omega) pos
            (limits start steps _ lo (by omega)).1
    exact .inr ⟨a15,slow 14 (by decide) (by decide) (by intro k; grind)⟩

/-- Supply the global clip charge directly from acceleration rules,
grounded input filtering and the geometry of the last departure.
The horizontal last-step speed cap is a conclusion. -/
theorem clip (run : CastleRuns.Run k (x - 1848*256)) (contact : 2419*256 ≤ x)
    (start : Start (p 0)) (steps : Moves p buttons j)
    (land : j = 15 → Landed p)
    (down : j = 15 → (p j).air = false → (buttons 14).val = 0)
    (pipe : 2436*256 ≤ (p j).x) :
    CastleRuns.Clip (k+5+j) := by
  refine ⟨k,x,j,p,run,contact,rfl,start,?_,pipe⟩
  intro i hi
  obtain ⟨_,_,_,r⟩ := steps i hi
  apply of_rule r
  intro final
  split at final
  · have eq : j = 15 := by omega
    subst i j
    exact finish start steps (land rfl) (down rfl) (by omega)
  contradiction

end Speedrun.Warps.Raised

#print axioms Speedrun.Warps.Raised.of_frames
#print axioms Speedrun.Warps.Raised.finish
#print axioms Speedrun.Warps.Raised.clip
