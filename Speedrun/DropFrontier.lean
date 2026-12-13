import Speedrun.AccelModel

namespace Speedrun.Warps.Drop
open World11 World11.Accel NES

/-- Upper bounds after k moves since tick 34. Keep both kinds of
trade-off, since the largest velocity can come from behind. -/
structure Node where
  speed : Int
  gain : Int
  right : Bool

def rows : Nat → List Node
  | 0 => [⟨5320,0,true⟩]
  | 1 => [⟨5548,336,true⟩, ⟨5472,336,false⟩]
  | 2 => [⟨5928,704,true⟩, ⟨5776,688,false⟩]
  | 3 => [⟨6156,1088,true⟩, ⟨6080,1072,false⟩, ⟨6232,1072,true⟩]
  | 4 => [⟨6308,1472,false⟩, ⟨6536,1472,true⟩, ⟨6384,1456,false⟩]
  | 5 => [⟨6764,1888,true⟩, ⟨6399,1856,false⟩, ⟨6840,1872,true⟩]
  | 6 => [⟨6992,2320,true⟩, ⟨7068,2304,true⟩, ⟨6688,2288,false⟩]
  | 7 => [⟨7220,2768,true⟩, ⟨7296,2752,true⟩, ⟨6916,2736,false⟩, ⟨7144,2720,false⟩]
  | 8 => [⟨7448,3232,true⟩, ⟨7068,3200,false⟩, ⟨7524,3216,true⟩, ⟨7600,3184,true⟩, ⟨7600,3184,false⟩]
  | 9 => [⟨7752,3696,true⟩, ⟨8056,3680,true⟩, ⟨8056,3680,false⟩]
  | 10 => [⟨8512,4208,true⟩, ⟨8512,4208,false⟩]
  | 11 => [⟨8968,4768,true⟩, ⟨8968,4768,false⟩]
  | 12 => [⟨9424,5344,true⟩, ⟨9424,5344,false⟩]
  | 13 => [⟨9880,5952,true⟩, ⟨9880,5952,false⟩]
  | _ => []

def Node.covers (n : Node) (k : Nat) (base : Int) (s : State) :=
  s.v ≤ n.speed ∧ s.x ≤ base + n.gain ∧ (s.face = 1 ↔ n.right = true) ∧
    (k < 4 → s.hot = true → s.v ≤ 456*(k : Int))

def Node.limit (n : Node) (forward : Bool) :=
  if forward then n.speed + (if n.right then 228 else 456)
  else if n.right then max (n.speed-152) (min 6399 (n.speed+152))
  else if 6400 ≤ n.speed then n.speed+456 else min 6399 (n.speed+304)

def Node.ok (n : Node) (k : Nat) :=
  5320 ≤ n.speed ∧ (k < 4 → n.speed < 6400) ∧ (4 ≤ k → 6247 ≤ n.speed)

def Node.le (n : Node) (right : Bool) (t : Node) :=
  t.right = right ∧ n.limit right ≤ t.speed ∧
    n.gain + 16*(n.limit right / 256) ≤ t.gain

theorem complete : ∀ k : Fin 13, ∀ n ∈ rows k.val, n.ok k.val ∧
    ∀ b, ∃ t ∈ rows (k.val+1), n.le b t := by
  unfold Node.ok Node.le
  decide +kernel

private theorem away (r : Rule j s t m u a p) (turn : t.face ≠ 1)
    (high : 6400 ≤ t.v) : (s.face = 1 ∧ t.v ≤ s.v-152) ∨ (s.face ≠ 1 ∧ 6400 ≤ s.v) := by
  have h := r.late
  cases h1 : s.air <;> cases h2 : t.air <;> by_cases f : s.face = 1 <;>
    simp [Dash.late,State.sample,h1,h2,f,turn] at h ⊢ <;> omega

private theorem fast (r : Rule j s t m u a p) (pos : 256 ≤ s.v) (right : s.face = 1) :
    a ≤ 228 := by
  have ad := r.adder
  simp [r.direction pos,right] at ad
  repeat' split at ad
  all_goals omega

/-- Before reaching running speed, keeping a non-right facing
cannot use a running gain. After that the walking clamp or an
actual brake is needed to turn away from Right. -/
theorem stepLimit {n : Node} (r : Rule j s t m u a p)
    (h : n.covers k base s) (ok : n.ok k) :
    t.v ≤ n.limit (decide (t.face = 1)) := by
  obtain ⟨upper,_,face,cold⟩ := h
  obtain ⟨floor,_,warm⟩ := ok
  have gain := r.gain
  have size := r.size
  have reset := r.reset
  have big : 5320 ≤ n.limit (decide (t.face = 1)) := by
    unfold Node.limit
    split <;> split <;> omega
  by_cases tiny : t.v ≤ 5320
  · omega
  have pos : 256 ≤ s.v := by omega
  have add := fast r pos
  by_cases forward : t.face = 1
  · simp only [Node.limit,← face,forward,decide_true,↓reduceIte]
    split <;> omega
  simp only [Node.limit,← face,forward,decide_false,Bool.false_eq_true,↓reduceIte]
  by_cases run : 6400 ≤ t.v
  · have := away r forward run
    split <;> omega
  by_cases close : 6247 ≤ n.speed
  · split <;> omega
  have small : k < 4 := by omega
  have no : p ≠ .run := by
    intro eq
    have sel := r.run eq
    have dir := r.direction pos
    have facing := r.facing
    split at sel
    · omega
    · rename_i ground
      simp [ground,sel,dir] at facing
      contradiction
  have off : s.hot = false := by
    cases e : s.hot
    · rfl
    · have := cold small e
      omega
  have ad := r.adder
  simp only [no,off,Bool.false_eq_true,false_or,↓reduceIte,show ¬s.v < -8192 by omega,show ¬8448 ≤ s.v by omega,r.direction pos] at ad
  split at ad <;> split <;> omega

theorem advance (r : Rule j s t m u a p) (atRow : n ∈ rows k)
    (time : k < 13) (h : n.covers k base s) :
    ∃ z ∈ rows (k+1), z.covers (k+1) base t := by
  obtain ⟨ok,all⟩ := complete ⟨k,time⟩ n atRow
  obtain ⟨z,mem,right,speed,dist⟩ := all (decide (t.face = 1))
  have cap := stepLimit r h ok
  have dx := r.position
  obtain ⟨upper,x,_,hot⟩ := h
  have nonneg : 0 ≤ n.limit (decide (t.face = 1)) := by
    have := ok.1
    unfold Node.limit
    split <;> split <;> omega
  refine ⟨z,mem,by omega,by omega,by simp [right],?_⟩
  intro early heat
  have := ok.2.1 (show k < 4 by omega)
  have := r.gain
  have := r.size
  have := r.reset
  rcases r.heat heat with h|h|h
  · have := hot (by omega) h
    omega
  · omega
  · omega

end Speedrun.Warps.Drop
