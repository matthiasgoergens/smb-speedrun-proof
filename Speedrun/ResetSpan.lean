import Speedrun.RetreatWindow
import Speedrun.QuietRetreat
import Speedrun.SideRetreat
import Speedrun.Restart
import Speedrun.ResetRetreat
import Speedrun.FastTrace
import Speedrun.ImpactJump
import Speedrun.DriftAverage
import Speedrun.ResetBrake
import Speedrun.PipeReset

namespace Speedrun.Warps.Skid
open Selector Offsets

/-- The two large resets lie in a single eleven-pixel falling band.
Only the two endpoints need a height constraint. -/
def FallingSpan (i j : Nat) (z : Int) :=
  ∃ (y u : Nat → Int) (g : Int), 96 ≤ g ∧ 0 ≤ u i ∧ y j - y i < 2816 ∧
    (∀ t, i ≤ t → t < j →
      y t + u t ≤ y (t+1) ∧ min 1024 (u t + g) ≤ u (t+1)) ∧
    (z < 478*256 → 135 ≤ g ∨ 115 ≤ u i) ∧
    (478*256 ≤ z → z < 479*256 → 101 ≤ g ∨ 16 ≤ u i)

/-- Only a slow first probe needs the earlier jump history. A release
at 478 or deeper needs no restriction on launch fraction or phase. -/
def FloorSpan (i j : Nat) (z : Int) :=
  ∃ (y u : Nat → Int) (row : Int), 0 ≤ u i ∧
    4096*row + 1280 ≤ y i ∧ y j < 4096*row + 4096 ∧
    (∀ t, i ≤ t → t < j →
      y t + u t ≤ y (t+1) ∧ min 1024 (u t + 96) ≤ u (t+1)) ∧
    (u i ≤ 114 → ∃ floorRow frac holding, 0 ≤ frac ∧ frac < 256 ∧
      MediumFlight (16*floorRow) holding (y i-frac) (u i) ∧
      (z < 478*256 → ¬ EightPhase (floorRow-row) (u i) frac))

theorem FloorSpan.short (path : FloorSpan i j z) (gap : i+7 ≤ j)
    (deep : 478*256 ≤ z → i+8 ≤ j) : False := by
  obtain ⟨y,u,row,down,low,high,step,phase⟩ := path
  obtain ⟨dist,_,_,slow,late⟩ :=
    bandDistance i j gap (by decide : (96 : Int) ≤ 96) down (by omega) step
  obtain ⟨floorRow,frac,holding,lo,hi,flight,avoid⟩ := phase slow
  have hit := flight.eight lo hi down slow low (by omega)
  have far : 478*256 ≤ z := Int.le_of_not_gt (fun early ↦ avoid early hit)
  have := (late (deep far)).2.1
  unfold EightPhase at hit
  omega

/-- Locate an early reset using total movement on either side.
The prefix starts at impact, the suffix at the newly reset speed. -/
theorem BurstSteps.resetWindow (steps : BurstSteps x v f (a+1) b)
    (start : v (a+1) ≤ 255) (time : b-a-1 ≤ 15)
    (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (lo : a+1 ≤ i) (early : i+8 ≤ b) (first : LargeReset x v i) :
    463*256 ≤ x (i+1) ∧ x (i+1) < 477*256 := by
  have pre := steps.average start (by omega : a+1+(i-a) ≤ b) (by omega)
  rw [show a+1+(i-a) = i+1 by omega] at pre
  have tail : BurstSteps x v f (i+1) b := fun t l h ↦ steps t (by omega) h
  have post := tail.average first.1 (by omega : i+1+(b-i-1) ≤ b) (by omega)
  rw [show i+1+(b-i-1) = b by omega] at post
  omega

def ResetSign (rom : ROM) (x : Nat → Int) (i : Nat) (w : Int) :=
  0 ≤ w ∨ (StripCode rom ∧ RapidChoice rom (x i) (x (i+1)) (FootPass rom w))

/-- Near 477 the fall must already be fast. One pixel deeper a
medium-flight phase check suffices. At 479 no phase is needed. -/
def ResetSpan (rom : ROM) (x v : Nat → Int) (a b : Nat) :=
  ∀ i m j, a+1 ≤ i → i ≤ m → m+6 ≤ j → j < b →
    LargeReset x v i → LargeReset x v m → LargeReset x v j →
    x (m+1) < 479*256 → (∀ t, m < t → t ≤ b → 469*256 ≤ x t) →
    477*256 ≤ x b → i+7 ≤ j →
    (478*256 ≤ x b → i+8 ≤ j) → (479*256 ≤ x b → i+9 ≤ j) →
    FallingSpan i j (x b) ∨ (478*256 ≤ x b ∧ DescentPair i j) ∨
      FloorSpan i j (x b) ∨
      ((∃ y u, FastPath rom x y u m j) ∨ FastTrace rom x i m j) ∨
      Restart rom x v i j ∨ ResetLaunch rom x a i (ResetSign rom x i)

def SpanChoice (rom : ROM) (x v : Nat → Int) (a c : Nat) :=
  (EarlyBump x v (a+1) c ∨ RetreatPass x v (a+1) c) ∨ ResetSpan rom x v a c

/-- Either account for two backwards wall corrections, or check the
reset span through release or just up to the first exit from the strip. -/
def ResetCheck (rom : ROM) (x v : Nat → Int) (a b : Nat) :=
  (∃ d e, a+1 ≤ d ∧ d < e ∧ e < b ∧ SideRetreat rom x v d ∧ SideRetreat rom x v e) ∨
  TwoBacks x v (a+1) b ∨ SpanChoice rom x v a b ∨
    ∀ c, a+1 ≤ c → c ≤ b → (∀ t, a+1 ≤ t → t ≤ c → x t < 479*256) →
      (c=b ∨ (c<b ∧ 479*256 ≤ x (c+1) ∧ 478*256 ≤ x c)) → SpanChoice rom x v a c

theorem ResetCheck.near (code : PairCode rom) (floor : BandCode rom) (loop : Side.Code rom)
    (column : ColumnCode rom) (gate : FootGate rom) (init : x 0 ≤ 40*256)
    (steps : BurstSteps x v f (a+1) b)
    (start : v (a+1) ≤ 255) (candidate : FourTwo.Contender x a b)
    (opening : Drop.Opening x s) (leftImpact : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256)
    (deadline : a = 200 → b = 213 → 477*256 ≤ x b → x b < 478*256 → lost x b ≤ 14112)
    (quiet : ¬ FastFour x v (a+1) b)
    (check : ResetCheck rom x v a b) : x b < 477*256 := by
  apply Int.lt_of_not_ge
  intro far
  obtain ⟨eight,nine,ten⟩ := steps.deep start candidate opening right deadline quiet
  have time := (shortlist candidate opening).1
  rcases check with ⟨d,e,lo,order,hi,one,two⟩ | backs | checks
  · have backs := TwoBacks.ofSides code loop column lo order hi one two
    exact backs.excluded steps start candidate opening right far deadline quiet
  · exact backs.excluded steps start candidate opening right far deadline quiet
  obtain ⟨c,le,cover,reach,check⟩ : ∃ c, a+1 ≤ c ∧ c ≤ b ∧
      (c=b ∨ (478*256 ≤ x c ∧ x c < 479*256 ∧ 9 ≤ resetCount x v (a+1) (c-(a+1)))) ∧
      SpanChoice rom x v a c := by
    rcases checks with full | clipped
    · have := candidate.1.2.2.1
      exact ⟨b,by omega,by omega,.inl rfl,full⟩
    obtain ⟨c,l,h,bound,exitCase⟩ := steps.inside start candidate opening right quiet
    refine ⟨c,l,h,?_,clipped c l h bound ?_⟩
    · rcases exitCase with eq | ⟨_,_,xlo,count⟩
      · exact .inl eq
      exact .inr ⟨xlo,bound c l (Nat.le_refl _),count⟩
    exact exitCase.imp id (fun h ↦ ⟨h.1,h.2.1,h.2.2.1⟩)
  have counts : 477*256 ≤ x c ∧ 8 ≤ resetCount x v (a+1) (c-(a+1)) ∧
      (478*256 ≤ x c → 9 ≤ resetCount x v (a+1) (c-(a+1))) ∧
      (479*256 ≤ x c → 10 ≤ resetCount x v (a+1) (c-(a+1))) := by
    rcases reach with eq | deep
    · rw [eq,show b-(a+1)=b-a-1 by omega]
      exact ⟨far,eight far,nine,ten⟩
    omega
  obtain ⟨farC,many,nineC,tenC⟩ := counts
  have prefixSteps : BurstSteps x v f (a+1) c := fun t l h ↦ steps t l (by omega)
  have prefixQuiet : ¬ FastFour x v (a+1) c := by
    rintro ⟨t,l,h,gain,fast⟩
    exact quiet ⟨t,l,by omega,gain,fast⟩
  have remain := steps.interval start time quiet le cover (Nat.le_refl _)
  have clock := ((schedule candidate opening).2.2 leftImpact right).1
  have cost : 640*(c : Int) - x c ≤ 14480 := by
    obtain ⟨_,_,_,_,_,_,_,_,r,g,trace,_⟩ := candidate.1
    have := (pairedRecovery trace).2
    have := candidate.2.1
    unfold lost at *
    omega
  rcases check with pass | check
  · have pre := candidate.2.2.1 s opening
    have hit := candidate.1.1
    have budget := retreatBudget candidate opening right far deadline
    unfold lost at pre deadline
    unfold slip at budget
    rcases pass with bump | pass
    · exact bump.excluded prefixSteps start (by omega) prefixQuiet (by unfold slip; omega)
    apply pass.excluded prefixSteps start (by omega) prefixQuiet (by omega) right cost farC
      (by unfold slip; omega)
    rcases reach with eq | deep
    · subst c
      exact fun one two h ↦ deadline one two far h
    omega
  obtain ⟨i,m,j,lo,order,room,hi,spread,first,mid,last,inside,after⟩ :=
    prefixSteps.threeResets start (by omega) prefixQuiet right (by omega) cost farC many
  obtain ⟨left,upper⟩ := steps.resetWindow start time right far lo (by omega) first
  rcases check i m j lo order room hi first mid last inside after farC (by omega) (by omega) (by omega) with
    ⟨y,u,g,rate,down,dist,moves,quick,medium⟩ | ⟨deep,pair⟩ | phase | fast | restart | launch
  · obtain ⟨len,gravity,speed,late⟩ := bandSpan i j (by omega) rate down dist moves
    by_cases deep : 478*256 ≤ x c
    · have := late (by omega)
      have := medium deep (by omega)
      omega
    have := quick (by omega)
    omega
  · have := pair.close
    omega
  · exact phase.short (by omega) (by omega)
  · obtain ⟨y,u,path⟩ := fast.elim id (fun trace ↦
      trace.project code.movement code.wall loop column gate order (by omega) room first mid last left upper
        inside (fun t l h ↦ after t l (by omega)))
    apply path.blocked floor room
    intro t l h
    have pre := steps.average start (by omega : a+1+(t-a) ≤ b) (by omega)
    rw [show a+1+(t-a)=t+1 by omega] at pre
    exact ⟨after _ (by omega) (by omega),by omega⟩
  · exact restart.excluded code loop column gate steps start candidate opening leftImpact right far quiet lo (by omega) last
  have avg := steps.average start (by omega : a+1+(b-a-1) ≤ b) (by omega)
  rw [show a+1+(b-a-1) = b by omega] at avg
  apply ResetLaunch.excluded code.movement init opening candidate (by omega) lo (by omega)
  obtain ⟨t,speed,w,origin,initial,flight,probe⟩ := launch
  refine ⟨t,speed,w,origin,initial,flight,?_⟩
  rcases probe with down | ⟨strip,choice⟩
  · exact down
  have := first.2
  exact (choice.required code.movement code.wall loop column strip
    (by omega) left (by omega)).down gate

/-- With a retreat, the contender budget alone rules out a burst.
Only a drift without such an event needs a separate check. -/
def DriftRetreat (rom : ROM) (x v : Nat → Int) (l b : Nat) :=
  ∃ d, l ≤ d ∧ d < b ∧ (SideRetreat rom x v d ∨ BackMove x v d ∨
    (v (d+1) ≤ 255 ∧ x (d+1)-x d ≤ -160))

theorem DriftRetreat.quiet (code : PairCode rom) (loop : Side.Code rom) (column : ColumnCode rom)
    (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (deadline : a = 200 → b = 213 → 477*256 ≤ x b → x b < 478*256 → lost x b ≤ 14112)
    (retreat : DriftRetreat rom x v (a+1) b) : ¬ FastFour x v (a+1) b := by
  obtain ⟨d,lo,hi,hit⟩ := retreat
  have time := (shortlist candidate opening).1
  have budget := retreatBudget candidate opening right far deadline
  have charge (back : BackMove x v d) : ¬ FastFour x v (a+1) b := by
    have clock := (schedule candidate opening).2.1
    have loss := back.net steps start (by omega) budget (by unfold slip; omega) lo hi
    exact steps.retreatQuiet start (by omega) budget lo hi back.1 loss.1
  rcases hit with side | back | ⟨stop,drop⟩
  · exact charge (side.back code loop column)
  · exact charge back
  exact steps.retreatQuiet start (by omega) budget lo hi stop drop

/-- Only an uninterrupted sequence of large resets on both sides
of the correction needs a span check. If even one reset is missing,
check either of the first two recovery moves at the surviving clock. -/
def RetreatSplit (rom : ROM) (x v : Nat → Int) (a b n : Nat) :=
  PipeScroll.FullTail rom x a b n ∧
  ∃ d, a+1 ≤ d ∧ d < b ∧ (SideRetreat rom x v d ∨ BackMove x v d) ∧
    ((∀ t, a+1 ≤ t → t < b → t ≠ d → LargeReset x v t) → ResetCheck rom x v a b) ∧
    (∀ i, Miss x v (a+1) b d i → MissWindow x v a b n d i → RecoveryContact rom x b)

theorem RetreatSplit.excluded (code : PairCode rom) (side : TopCode rom) (floor : BandCode rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (gate : FootGate rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s) (budget : PipeBudget x a b n)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (left : 466*256 ≤ x (a+1)) (right : x (a+1) < 469*256) (far : 477*256 ≤ x b)
    (steps : BurstSteps x v f (a+1) b) (start : v (a+1) ≤ 255)
    (check : RetreatSplit rom x v a b n) : False := by
  obtain ⟨tail,d,lo,hi,hit,dense,sparse⟩ := check
  have back := hit.elim (SideRetreat.back code loop column) id
  have allLarge (t : Nat) (l : a+1 ≤ t) (h : t < b) (ne : t ≠ d) : LargeReset x v t := by
    apply Classical.byContradiction
    intro no
    have miss : Miss x v (a+1) b d t := ⟨l,h,ne,no⟩
    have win := back.window code.movement room short candidate budget opening left right camera
      far tail steps start lo hi miss
    exact win.clear code side candidate (sparse t miss win)
  have quiet : ¬ FastFour x v (a+1) b := by
    rintro ⟨t,l,h,_,speed⟩
    have := speed (t+1) (by omega) (by omega)
    by_cases eq : t = d
    · subst t; have := back.1; omega
    have := (allLarge t (by omega) h eq).1
    omega
  apply Int.not_lt.mpr far
  apply (dense allLarge).near code floor loop column gate room.start steps start candidate opening
    left right _ quiet
  intro _ _ _ _
  have travel := mono room.cap (Nat.zero_le n) (Nat.le_refl _)
  have origin := room.start
  have pipe := room.pipe
  have price := tail.price code.movement room short candidate budget (by unfold lost at travel; omega)
  omega

/-- No first-push index or bound on the number of pushes is supplied.
The vertical checks concern only large resets, and the recovery
probe is needed only when the release is short. -/
def ResetCoverage (rom : ROM) (x : Nat → Int) (a b n : Nat) :=
  466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
  ∃ v f, Recovery.Trace x b 21 v f ∧
    (x b < 477*256 → TopContact rom (x (b+2)) (v 2) ∨ FeetContact rom (x (b+2)) (v 2)) ∧
    (477*256 ≤ x b → ∃ u g, u (a+1) ≤ (255 : Int) ∧ BurstSteps x u g (a+1) b ∧
      (RetreatSplit rom x u a b n ∨ (ResetCheck rom x u a b ∧
      let tail := (∃ r h air, Recovery.Trace x b 24 r h ∧ TailCalls rom x b r h air) ∨
        (PipeScroll.Entry x a b n ∧ PipeScroll.RecoveryWindow rom x b)
      ((¬ FastFour x u (a+1) b ∨ DriftRetreat rom x u (a+1) b) ∧ (a = 200 → b = 213 → x b < 478*256 → tail)) ∨
      (u b ≤ 255 ∧ BrakeAtReset rom x u (a+1) b ∧ tail))))

theorem ResetCoverage.excluded (code : PairCode rom) (side : TopCode rom) (floor : BandCode rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (gate : FootGate rom)
    (room : FreezeSearch.Room x n count) (short : n ≤ 576)
    (candidate : FourTwo.Contender x a b) (opening : Drop.Opening x s)
    (finish : b+21 ≤ n-6) (budget : PipeBudget x a b n)
    (camera : x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256)
    (cover : ResetCoverage rom x a b n) : False := by
  obtain ⟨left,right,v,f,recovery,contact,deep⟩ := cover
  have early := ((schedule candidate opening).2.2 left right).2.2.2.1
  have deadline (tail : (∃ r h air, Recovery.Trace x b 24 r h ∧ TailCalls rom x b r h air) ∨
      (PipeScroll.Entry x a b n ∧ PipeScroll.RecoveryWindow rom x b)) :
      lost x b ≤ 14096 := by
    rcases tail with ⟨_,_,_,trace,calls⟩ | ⟨entry,window⟩
    · exact (tailDeadline code.movement room short early trace calls).1
    have still := entry.still room short candidate budget
    have bound := (PipeScroll.limits code.movement room short finish candidate opening
      budget camera still window).2.1
    have := room.pipe
    omega
  have near : x b < 477*256 := by
    apply Int.lt_of_not_ge
    intro far
    obtain ⟨u,g,start,steps,splitCase | ⟨check,options⟩⟩ := deep far
    · exact splitCase.excluded code side floor loop column gate room short candidate opening
        budget camera left right far steps start
    apply Int.not_lt.mpr far
    rcases options with ⟨quiet,extra⟩ | ⟨stop,entry,tail⟩
    · have limit : a = 200 → b = 213 → 477*256 ≤ x b → x b < 478*256 → lost x b ≤ 14112 := by
        intro one two _ hi
        have := deadline (extra one two hi)
        omega
      apply check.near code floor loop column gate room.start steps start candidate opening left right limit
      exact quiet.elim id (DriftRetreat.quiet code loop column steps start candidate opening right far limit)
    have cost := deadline tail
    have quiet := entry.quiet code.movement code.wall loop column gate code.snap steps start stop candidate opening right far cost
    exact check.near code floor loop column gate room.start steps start candidate opening left right (by intros; omega) quiet
  obtain ⟨low,high,fast⟩ := secondByTrace candidate left recovery near
  rcases contact near with top | foot
  · have := top.slow side code.wall low high
    omega
  have := foot.slow code.direction code.foot code.probe code.scroll code.head code.bump
    code.wall low (by omega)
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.ResetCoverage.excluded

#print axioms Speedrun.Warps.Skid.FloorSpan.short
#print axioms Speedrun.Warps.Skid.BurstSteps.resetWindow
