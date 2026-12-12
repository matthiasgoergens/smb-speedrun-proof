import Speedrun.AccelModel
import Speedrun.DashWitness

namespace Speedrun.World11.Accel

/-- A return to ground before tick 22 must complete a continuous flight
compatible with the vertical jump bounds on flat terrain. -/
def Flat (input : Nat → Input) (k : Nat) : Prop :=
  ∃ j n c, ∃ y v : Nat → Int, j+n = k ∧
    (∀ i, j ≤ i → i < k → (input i).air = true) ∧
    y 0 = 0 ∧ v 0 = Jump.launch c ∧
    (∀ i < n, y (i+1) ≤ y i + v i ∧ v (i+1) ≤ v i + Jump.gravity c i) ∧
    0 < n ∧ 0 ≤ y n

structure Route (n : Nat) where
  path : Nat → Frame
  input : Nat → Input
  start : path 0 = initial
  step : ∀ k < n, k < 32 → path (k+1) = (path k).next (input k)
  floor : ∀ k < n, k < 22 → (path k).air = true → (input k).air = false → Flat input k
  tailCap : ∀ k < n, 32 ≤ k → (path (k+1)).x - (path k).x ≤ 640

namespace Route
variable {n : Nat} (r : Route n)

theorem airborne (k : Nat) (hk : k < n) (early : k < 22) (air : (r.path k).air = true)
    (face : (r.path k).face ≠ 1) : (r.input k).air = true := by
  by_cases failed : (r.input k).air = true
  · exact failed
  obtain ⟨j,m,c,y,v,len,span,start,speed,steps,pos,land⟩ :=
    r.floor k hk early air (by simpa using failed)
  have := Jump.landing c y v m start speed steps pos land
  have same : ∀ i ≤ k, (r.path i).face = 1 := by
    intro i
    induction i with
    | zero => intro; rw [r.start]; rfl
    | succ i ih =>
      intro le
      rw [r.step i (by omega) (by omega)]
      simp [Frame.next,span i (by omega) (by omega),ih (by omega)]
  exact False.elim <| face (same k (by omega))

theorem valid (k : Nat) (hk : k ≤ n) (short : k ≤ 32) :
    (r.path k).Ready ∧ Valid k (r.path k).project := by
  induction k with
  | zero =>
    rw [r.start]
    constructor
    · simp [Frame.Ready,initial,NES.Velocity.bounded,NES.speedLimit,NES.Velocity.units,NES.signedByte]
    · constructor <;> intros <;> first | contradiction | decide
  | succ i ih =>
    obtain ⟨ready,h⟩ := ih (by omega) (by omega)
    rw [r.step i (by omega) (by omega)]
    exact ⟨Frame.ready_next _ _ ready,
      (advance (Frame.rule _ _ i ready (r.airborne i (by omega))) h (by omega)).1⟩

theorem projects (k : Nat) (hk : k < n) :
    Dash.Step k (r.path k).project.sample (r.path (k+1)).project.sample := by
  by_cases short : k < 32
  · obtain ⟨ready,h⟩ := r.valid k (by omega) (by omega)
    rw [r.step k hk short]
    exact (advance (Frame.rule _ _ k ready (r.airborne k hk)) h short).2
  · exact ⟨r.tailCap k hk (by omega),fun h => absurd h short⟩

theorem arrival (pipe : atBonusPipe (r.path n).x.toNat) : Dash.Arrival n :=
  ⟨fun i => (r.path i).project.sample,by dsimp only; rw [r.start]; rfl,by dsimp only; rw [r.start]; rfl,r.projects,pipe⟩

theorem lower (pipe : atBonusPipe (r.path n).x.toNat) : 368 ≤ n :=
  Dash.pipe_optimal.2 n (r.arrival pipe)

end Route
end Speedrun.World11.Accel

#print axioms Speedrun.World11.Accel.Route.lower
