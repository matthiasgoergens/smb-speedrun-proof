import Speedrun.PoleContact
import Speedrun.JumpFlight

namespace Speedrun.World11.Castle

/-- Translate the pipe exit at X = 2616 to the Dash origin X = 40.
The end is measured relative to X = 3158 as in PoleHop. -/
def Approach (n : Nat) (x : Int) : Prop :=
  ∃ path : Nat → Dash.Sample,
    (path 0).x ≤ 40 * 256 ∧ (path 0).v ≤ 0 ∧
    (∀ k < n, Dash.Step k (path k) (path (k+1))) ∧
    x = (path n).x - (3158 - 2616 + 40) * 256

theorem approach_bound (run : Approach n x) (early : n ≤ 232) : x ≤ -976 := by
  obtain ⟨path, start, rest, steps, rfl⟩ := run
  have pos := (Dash.bound path n start rest steps).1
  by_cases small : n < 32
  · have coarse : Dash.reach n ≤ 10240 + 640 * (n : Int) := by
      clear steps pos early small
      induction n with
      | zero => decide
      | succ k ih => rw [Dash.reach]; omega
    omega
  · have eq := Dash.tail (n - 32)
    rw [show 32 + (n - 32) = n by omega] at eq
    omega

/-- A landing by tick 236 allows at most two effective pushes. Even
if all three foot checks occur, the first is too far from the pole
to finish inside the foot column. -/
theorem short_contact (approach : Approach n start.x)
    (run : Runs Foot k start finish) (outside : start.x < -512)
    (short : k ≤ 3) (early : n + k + 1 ≤ 236) :
    ∃ m ≤ 2, Limit m finish := by
  by_cases few : k ≤ 2
  · exact ⟨k, few, foot_limit run outside short⟩
  have eq : k = 3 := by omega
  subst k
  obtain ⟨mid, first, rest⟩ := run.uncons
  have bound := approach_bound approach (by omega)
  have far : mid.x < -512 := by
    rcases first with far | ⟨⟨_, _, _, push⟩, _⟩
    · exact far
    split at push <;> omega
  exact ⟨2, by decide, foot_limit rest far (by decide)⟩

theorem shallow_landing (lim : Limit m s) (few : m ≤ 2)
    (step : Floor s t) : t.x < 0 := by
  unfold Limit at lim
  rcases step with far | ⟨_, cap, deep⟩
  · omega
  by_cases near : -512 ≤ s.x
  · have push := (deep near).1
    cases b : s.blocked <;> simp [b] at lim push <;> omega
  · omega

theorem shallow_wait (run : Runs Floor k a b) (init : a.x < 0) : b.x < 0 := by
  induction run with
  | zero => exact init
  | @tick _ _ s _ _ step ih =>
    have prev := ih init
    rcases step with far | ⟨_, cap, deep⟩
    · omega
    by_cases near : -512 ≤ s.x
    · have push := (deep near).1
      omega
    · omega

theorem slow_hop_depth (a b c : Hop) (h : History)
    (stop : a.x < -768 ∨ a.v ≤ 255)
    (one : BaseStep a b) (two : BaseStep b c) (three : GrabStep c h) :
    0 ≤ a.x := by
  obtain ⟨w, gain, cap, wall⟩ := one
  obtain ⟨u, gain₂, cap₂, wall₂⟩ := two
  obtain ⟨v, gain₃, cap₃, grab, _⟩ := three
  dsimp only at wall wall₂
  split at wall <;> split at wall₂ <;> omega

/-- Include all three rising calls in the last room. The two-call
alternative is ruled out independently of the room clock. -/
def TimedRise (s : Fall) (h : History) (ticks : Nat) : Prop :=
  (ticks = 2 ∧ 25 ≤ s.absolute ∧ ∃ b, BaseStep s.toHop b ∧ GrabStep b h) ∨
  (ticks = 3 ∧ ∃ b c, BaseStep s.toHop b ∧ BaseStep b c ∧ GrabStep c h)

/-- The same k ticks project to the vertical foot band and the
horizontal contact sequence. Allow the older integer drop test
as an alternative when only integer height samples are available. -/
inductive Checks (k : Nat) (start finish : Fall) : Prop where
  | integer (y z : Int) (run : Runs Descend k ⟨start,y⟩ ⟨finish,z⟩)
  | gravity (band : World11.Descent.Band k)
      (run : Runs (fun s t => ∃ d, FootContact s t d) k start finish)

theorem Checks.project (checks : Checks k start finish) (outside : start.x < -512) :
    Runs Foot k start finish ∧ Reset finish ∧ k ≤ 3 := by
  cases checks with
  | integer y z run =>
    obtain ⟨feet,reset,bound⟩ := project_descent run outside
    exact ⟨feet,reset,by simp only at bound; omega⟩
  | gravity band run =>
    have short := World11.Descent.at_most_three band
    suffices Runs Foot k start finish ∧ Reset finish from ⟨this.1,this.2,short⟩
    clear band short
    induction run with
    | zero => exact ⟨.zero _, fun _ => by omega⟩
    | tick _ edge ih =>
      obtain ⟨prev,reset⟩ := ih outside
      obtain ⟨d,contact⟩ := edge
      obtain ⟨step,next⟩ := foot_project reset contact
      exact ⟨.tick prev step,next⟩

def ReturnRoom (last : Nat) (h : History) : Prop :=
  ∃ n k delay rise start finish a b d,
    Approach n start.x ∧ start.x < -512 ∧
    Checks k start finish ∧ SideContact finish a d ∧
    Runs Floor delay a b ∧ TimedRise b h rise ∧ n + k + 1 + delay + rise ≤ last

theorem return_bound (room : ReturnRoom last h) :
    240 ≤ last ∧ ¬ h.fastWalk := by
  obtain ⟨n, k, delay, rise, start, finish, a, b, d,
    approach, outside, descent, side, waits, grab, clock⟩ := room
  obtain ⟨feet, reset, short⟩ := descent.project outside
  have launch := wait_on_floor waits (landing feet outside short (side_project reset side))
  rcases grab with ⟨_, fast, _, one, two⟩ | ⟨rfl, x, y, one, two, three⟩
  · exact False.elim (no_fast_grab launch fast one two)
  refine ⟨?_, no_fast_walk launch one two three⟩
  apply Nat.le_of_not_gt
  intro earlier
  obtain ⟨m, few, lim⟩ := short_contact approach feet outside short (by omega)
  have shallow := shallow_wait waits (shallow_landing lim few (side_project reset side))
  exact (Int.not_le.mpr shallow) (slow_hop_depth _ _ _ _ launch.2.1 one two three)

theorem pipe_no_improvement (route : Route.PipeRoute first bonus last walk load)
    (underground : 111 ≤ bonus) (room : ReturnRoom last h)
    (ordinary : h.atDoor walk) : 1942 ≤ load := by
  obtain ⟨long, slow⟩ := return_bound room
  apply Nat.le_of_not_gt
  intro earlier
  rcases improvement_cases h route earlier underground ordinary with short | fast
  · omega
  · exact slow fast.2.2.2.2

end Speedrun.World11.Castle

#print axioms Speedrun.World11.Castle.return_bound
#print axioms Speedrun.World11.Castle.pipe_no_improvement
