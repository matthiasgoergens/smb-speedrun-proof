import Speedrun.Return

namespace Speedrun.World11.Castle.Slide

/-- End of the grab tick or a later tick. Heights include the dummy
fraction bytes at $0416 and $041c. -/
structure State where
  player : Nat
  flag : Nat
  released : Bool
  deriving DecidableEq, Repr

/-- FlagpoleRoutine tests the heights before moving the flag.
ADC $ff followed by ADC $01 advances it by 511 subpixels. -/
def score (player flag : Nat) : State :=
  if 162*256 ≤ player ∨ 170*256 ≤ flag then ⟨player, flag, true⟩
  else ⟨player, flag+511, false⟩

def grab (player dummy : Nat) := score player (48*256 + dummy)

/-- FlagpoleSlide forces Down below $9e, using speed 1 and force
255. At Y = 161 the foot check snaps to 160, retaining the fraction. -/
def climb (y : Nat) : Nat :=
  if y < 158*256 then y+511 else if 161*256 ≤ y then y-256 else y

def step (s : State) : State :=
  if s.released then s else
  score (climb s.player) s.flag

def Tick (s t : State) : Prop := t = s ∨ t = step s

theorem flag_distance (run : Runs Tick n (grab y dummy) finish)
    (high : y < 162*256) (byte : dummy < 256) (done : finish.released = true) :
    122*256 ≤ dummy + 511*n := by
  have bounds : finish.player < 162*256 ∧ finish.flag ≤ 48*256 + dummy + 511*(n+1) ∧
      (finish.released = true → 170*256 ≤ 48*256 + dummy + 511*n) := by
    clear done
    generalize init : grab y dummy = initial at run
    induction run with
    | zero s =>
      subst s
      unfold grab score
      split
      · omega
      · simp [show y < 41472 by omega]
    | @tick k _ s t prev edge ih =>
      specialize ih init
      rcases edge with rfl | rfl
      · exact ⟨ih.1, by omega, fun h => by have := ih.2.2 h; omega⟩
      have low : climb s.player < 162*256 := by
        unfold climb
        split
        · omega
        · split <;> omega
      unfold step
      split
      · exact ⟨ih.1, by omega, fun h => by have := ih.2.2 h; omega⟩
      unfold score
      split
      · exact ⟨low, by dsimp; omega, fun _ => by omega⟩
      · exact ⟨low, by dsimp; omega, by simp⟩
  have := bounds.2.2 done
  omega

theorem slide_time (run : Runs Tick n (grab y dummy) finish)
    (high : y < 162*256) (byte : dummy < 256) (done : finish.released = true) :
    61 ≤ n ∧ (dummy < 61 → 62 ≤ n) := by
  have := flag_distance run high byte done
  omega

-- The weaker bound is necessary when the initial dummy is unknown.
example : (Nat.repeat step 61 (grab 0 61)).released = true := by decide +kernel
example : (Nat.repeat step 61 (grab 0 60)).released = false := by decide +kernel
example : (Nat.repeat step 62 (grab 0 0)).released = true := by decide +kernel

/-- After the second side change, allow even the running cap and
the largest doubled acceleration at every step. -/
def reach : Nat → Nat
  | 0 => 0
  | n+1 => reach n + 16 * min 40 (456*(n+1)/256)

theorem reach_mono (le : m ≤ n) : reach m ≤ reach n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [reach]; omega

def Stride (s t : Hop) : Prop :=
  t.v ≤ max 0 s.v + 456 ∧ t.x ≤ s.x + 16 * min 40 (t.v / 256)

theorem walk_time (run : Runs Stride k start finish)
    (rest : start.v ≤ 0) (snap : start.x < 3180*256)
    (door : 3267*256 ≤ finish.x) : 46 ≤ k := by
  have bounds : finish.v ≤ 456*(k : Int) ∧ finish.x ≤ start.x + reach k := by
    clear door
    induction run with
    | zero => simp [reach,rest]
    | tick _ edge ih =>
      unfold Stride at edge
      rw [reach]
      push_cast
      omega
  apply Nat.le_of_not_gt
  intro early
  have := reach_mono (show k ≤ 45 by omega)
  have dist : reach 45 = 85*256 := by decide
  omega

/-- At engine 5 the climb timer may already be zero. Two side
changes are required, and the first reloads the timer with 24. -/
def Dismount (ticks : Nat) : Prop :=
  ∃ delay gap k start finish,
    Runs (fun s t : Nat => s ≤ t+1) gap 24 0 ∧
    Runs Stride k start finish ∧ start.v ≤ 0 ∧ start.x < 3180*256 ∧
    3267*256 ≤ finish.x ∧ delay + 1 + gap + k ≤ ticks

theorem dismount_time (run : Dismount ticks) : 71 ≤ ticks := by
  obtain ⟨_,_,_,_,_,timer,walk,rest,snap,door,elapsed⟩ := run
  have gap := timer.potential id (by intros; assumption)
  simp only [id] at gap
  have := walk_time walk rest snap door
  omega

def HighGrab (last walk : Nat) : Prop :=
  ∃ x y dummy n finish tail,
    Approach last x ∧ 0 ≤ x ∧ y < 162*256 ∧ dummy < 256 ∧
    Runs Tick n (grab y dummy) finish ∧ finish.released = true ∧
    Dismount tail ∧ n + tail ≤ walk

theorem high_bound (route : HighGrab last walk) : 234 ≤ last ∧ 132 ≤ walk := by
  obtain ⟨x,y,dummy,n,finish,tail,approach,zone,high,byte,slide,done,run,clock⟩ := route
  have := slide_time slide high byte done
  have := dismount_time run
  refine ⟨?_, by omega⟩
  by_cases early : last ≤ 232
  · have := approach_bound approach early
    omega
  by_cases eq : last = 233
  · subst last
    obtain ⟨path,start,rest,steps,rfl⟩ := approach
    have := (Dash.bound path 233 start rest steps).1
    have tail := Dash.tail 201
    rw [show 32 + 201 = 233 by decide] at tail
    omega
  · omega

theorem no_improvement (route : Route.PipeRoute first bonus last walk load)
    (underground : 111 ≤ bonus) (high : HighGrab last walk) : 1942 ≤ load := by
  apply Nat.le_of_not_gt
  intro earlier
  have budget := (Route.earlier_final_room route earlier underground).1
  have bounds := high_bound high
  unfold Route.cost Route.drops at budget
  omega

end Speedrun.World11.Castle.Slide

#print axioms Speedrun.World11.Castle.Slide.no_improvement
