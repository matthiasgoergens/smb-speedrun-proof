import Speedrun.Rebound
import Speedrun.FlagWitness

namespace Speedrun.Warps.Bullet
open World11 World11.Castle World11.Route

/-- A deep foot check on the release frame can hit the base in
place of the door. Translate X to the 1-1 pole coordinates. For a
two-tick jump retain just the last two horizontal updates. -/
def Ground :=
  ∃ (a : Fall) (h : History) (n : Nat) (y v : Nat → Int) (x height : Int),
    Launch a ∧ Window.Rise a.absolute n y v ∧
    Window.contact x (y n / 256) (decide (v n < 0)) = some height ∧
    5 ≤ height % 16 ∧ 162 ≤ height ∧
    (n = 2 → ∃ b, BaseStep a.toHop b ∧ GrabStep b h)

theorem no_ground : ¬ Ground := by
  rintro ⟨a,h,n,y,v,x,height,launch,rise,hit,deep,low,last⟩
  obtain ⟨up,same,lo,hi,_⟩ := Window.immediate hit low
  rcases Window.window rise (of_decide_eq_true up) lo hi with ⟨fast,two,_⟩ | slow
  · obtain ⟨b,one,grab⟩ := last two
    exact no_fast_grab launch fast one grab
  · omega

/-- A surface run either pays for an ordinary dismount or hits the
base after a jump from the floor or an enemy bounce. Permit every
finish after a pipe detour. -/
def End (grab walk elapsed : Nat) :=
  (Surface 3440 grab ∧ Finish 401 grab walk elapsed ∧
    (Door walk ∨ Ground ∨ Rebound.Bounce grab)) ∨
  Pipe 3200 401 walk elapsed

theorem lower (run : End grab walk elapsed) : 1977 ≤ elapsed := by
  apply Nat.le_of_not_gt
  intro early
  rcases run with ⟨path,clock,kind⟩ | pipe
  · have limit := eight_two (.inl ⟨path,clock⟩) early
    rcases kind with door | ground | bounce
    · have := door_time door
      omega
    · exact no_ground ground
    · have := Rebound.late bounce
      omega
  · have := eight_two (n := 0) (.inr pipe) early
    obtain ⟨path,start,_,_,goal⟩ := this.1
    omega

/-- Reference stomp and four airborne updates in subpixels. The
origin and pole approaches use the standing-start relaxation. -/
theorem reference : End 1496 1 1977 := by
  refine .inl ⟨surface (by decide),⟨1868,0,by decide,prompt 1868⟩,.inr (.inr ?_)⟩
  refine ⟨1492,4,3426,⟨44536,-768⟩,⟨42328,-192⟩,879696,3158,165,rfl,
    .bill 3056 1246 (by decide) (by decide) (surface (by decide)) (by decide),
    ?_,by decide,by decide,by decide,by decide,by decide⟩
  let a : Rebound.Air := ⟨44536,-768⟩
  let b : Rebound.Air := ⟨43768,-624⟩
  let c : Rebound.Air := ⟨43144,-480⟩
  let d : Rebound.Air := ⟨42664,-336⟩
  have ab : Rebound.Step a b := by unfold Rebound.Step a b; decide
  have bc : Rebound.Step b c := by unfold Rebound.Step b c; decide
  have cd : Rebound.Step c d := by unfold Rebound.Step c d; decide
  exact .tick (.tick (.tick (.tick (.zero a) ab) bc) cd)
    (by unfold Rebound.Step d; decide)

theorem optimal : (∃ grab walk, End grab walk 1977) ∧
    ∀ grab walk elapsed, End grab walk elapsed → 1977 ≤ elapsed :=
  ⟨⟨1496,1,reference⟩,fun _ _ _ => lower⟩

end Speedrun.Warps.Bullet
#print axioms Speedrun.Warps.Bullet.optimal
