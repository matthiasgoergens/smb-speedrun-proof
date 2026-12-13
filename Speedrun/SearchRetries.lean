import Speedrun.GlobalClocks
import Speedrun.Chronology

namespace Speedrun.Warps.Retry
open Selector DrawClock

/-- Split a direct course at an uninterrupted 4-2 search. The
other intervals may lose lives. Count losses in 8-3 separately. -/
def AroundWith (guard : Nat → Prop) (rom : ROM) (frames other hammer : Nat) :=
  ∃ a b c i j n cost x s count t wait deaths last,
    Schedule rom [.boot,.one,.tunnel,.four] a i ∧
    FourTwo.Search n count x ∧ Drop.Opening x s ∧
    Card 19 4 (542+n+48+27+48) cost ∧
    Schedule rom [.eight,.bullet] b j ∧ Schedule rom [.hammer] c hammer ∧
    Attempts rom 8 4 40 40 t wait deaths ∧ AnyPercent.CastleRoute last ∧
    3+a+cost+b+c+t+wait+last ≤ frames ∧ other = i+j+deaths ∧ guard c

abbrev AroundFour := AroundWith (fun _ ↦ True)

theorem aroundCost {guard : Nat → Prop} (safe : Code rom) (h : AroundWith guard rom frames other hammer) :
    ∃ c, Schedule rom [.hammer] c hammer ∧ 2101 + 13*hammer ≤ c ∧
      15743 + 21*other + c ≤ frames ∧ guard c := by
  obtain ⟨a,b,c,i,j,n,cost,x,s,count,t,wait,deaths,last,
    pre,path,opening,card,mid,endStage,attempts,⟨_,castle⟩,time,rfl,guarded⟩ := h
  have first : 6037 + 21*i ≤ a := withoutHammer safe pre (by decide)
  have middle : 5189 + 21*j ≤ b := withoutHammer safe mid (by decide)
  have lastStage : 2101 + 13*hammer ≤ c := bound safe endStage
  have := (progress safe .castle attempts).1
  have final : 2644 ≤ last := CastlePath.lower castle
  have roof : 1870 ≤ cost := by
    apply Nat.le_of_not_lt
    intro early
    obtain ⟨_,_,_,_,_,finish,total,room,camera,candidate,_⟩ :=
      FourTwo.contenderCamera path card (by omega)
    obtain ⟨_,grid,lo,hi⟩ := card
    have := (Skid.pipeBudget room (by omega) finish candidate opening camera).1
    omega
  exact ⟨c,endStage,lastStage,by omega,guarded⟩

theorem aroundBound (safe : Code rom) (h : AroundFour rom frames other hammer) :
    17844 + 21*other + 13*hammer ≤ frames := by
  obtain ⟨_,_,_,_,_⟩ := aroundCost safe h
  omega

/-- A loss that fits the saved frame rule must occur on camera
page zero. Count movement on both attempts, excluding the delay. -/
theorem hammerWindow (safe : Code rom)
    (code : ∀ test, select rom 8 3 camera s test = test page)
    (move : Travel 640 (256*camera.toNat-40) t) (delay : Delay wait)
    (finish : Travel 640 (3408-(256*page.toNat+40)) n)
    (short : flag 301 0 0 0 153 (t+n) + wait ≤ 2121) :
    camera = 0 ∧ page = 0 ∧ 1348 ≤ n ∧ t+n ≤ 1355 ∧ 229 ≤ wait ∧ wait ≤ 236 := by
  have chosen := code (fun b ↦ b == page)
  rw [safe .hammer,beq_self_eq_true] at chosen
  have eq : (0 : Byte) = page := eq_of_beq chosen
  subst page
  have spent := travel_bound move
  have reset := delay_bound delay
  have goal := travel_bound finish
  simp [flag,World11.Route.drops] at short
  simp at goal
  have zero : camera = 0 := by
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  exact ⟨zero,rfl,by omega,by omega,by omega,by omega⟩

theorem aroundExample (safe : Code rom) (s : CPU) : AroundFour rom 17857 0 1 := by
  have pre : Schedule rom [.boot,.one,.tunnel,.four] 6037 0 :=
    .ordinary (Chronology.part (by decide)) (.ordinary (Chronology.part (by decide))
      (.ordinary (Chronology.part (by decide)) (.ordinary (Chronology.part (by decide)) .nil)))
  have mid : Schedule rom [.eight,.bullet] 5189 0 :=
    .ordinary (Chronology.part (by decide)) (.ordinary (Chronology.part (by decide)) .nil)
  have last : Schedule rom [.hammer] 2114 1 := .retry (calibration safe s) .nil
  exact ⟨_,_,_,_,_,1049,1870,_,_,_,0,0,0,2644,pre,OpenFourExample.search,
    OpenFourExample.opening,OpenFourExample.direct.toEight,mid,last,.done (cruise (by decide)),
    AnyPercent.castle_ref.route,by decide,rfl,trivial⟩

end Speedrun.Warps.Retry
#print axioms Speedrun.Warps.Retry.hammerWindow
#print axioms Speedrun.Warps.Retry.aroundBound
#print axioms Speedrun.Warps.Retry.aroundExample

namespace Speedrun.Warps.WorldStore
open Selector

variable {step : Nat → Nat → Nat → Prop}

/-- Keep the ordinary search histories. Also allow a direct
checkpoint schedule, with or without the open 4-2 search. -/
def RetrySearch (rom : ROM) (step : Nat → Nat → Nat → Prop)
    (ws es : List Nat) (axe losses : Nat) :=
  (losses = 0 ∧ SearchRun step ws es axe) ∨
  (Log step 1 ws es ∧ ws = target ∧
    (Retry.Direct rom AnyPercent.CastleRoute axe losses ∨
      ∃ other hammer, Retry.AroundFour rom axe other hammer ∧ losses = other+hammer))

theorem retryFaster (ok : Sound step) (safe : Retry.Code rom)
    (run : RetrySearch rom step ws es axe losses) (fast : axe < 17865) :
    ws = target ∧ (∃ p q, es = [p,q] ∧ 2816 ≤ p ∧ 768 ≤ q) ∧
    17844 + 13*losses ≤ axe ∧ (losses = 0 ∨
      (losses = 1 ∧ Retry.AroundFour rom axe 0 1)) := by
  rcases run with ⟨rfl,h⟩ | ⟨log,rfl,path⟩
  · obtain ⟨route,edges,low,_⟩ := globalClocks ok h fast
    exact ⟨route,edges,low,.inl rfl⟩
  rcases path with direct | ⟨other,hammer,h,rfl⟩
  · have := Retry.lower safe direct
    omega
  have := Retry.aroundBound safe h
  have zero : other = 0 := by omega
  subst other
  refine ⟨rfl,log.targetEdges ok,by omega,?_⟩
  rcases (by omega : hammer = 0 ∨ hammer = 1) with rfl|rfl
  · exact .inl rfl
  exact .inr ⟨rfl,h⟩

theorem earlyLoss (ok : Sound step) (safe : Retry.Code rom)
    (run : RetrySearch rom step ws es axe losses)
    (fast : axe < 17865) (loss : 0 < losses) :
    losses = 1 ∧ 17857 ≤ axe ∧
    ∃ c, Retry.Schedule rom [.hammer] c 1 ∧ 2114 ≤ c ∧ c ≤ 2121 := by
  obtain ⟨_,_,price,noLoss | ⟨one,h⟩⟩ := retryFaster ok safe run fast
  · omega
  obtain ⟨c,part,low,high,_⟩ := Retry.aroundCost safe h
  exact ⟨one,by omega,c,part,low,by omega⟩

theorem retryTight (ok : Sound step) (safe : Retry.Code rom)
    (one : step 1 4 2816) (four : step 4 8 768) (s : CPU) :
    RetrySearch rom step target [2816,768] 17857 1 ∧
    ∀ ws es axe k, RetrySearch rom step ws es axe k → 0 < k → 17857 ≤ axe := by
  refine ⟨.inr ⟨.via one (.via four .axe),rfl,.inr ⟨0,1,Retry.aroundExample safe s,rfl⟩⟩,?_⟩
  intro ws es axe k h pos
  by_cases fast : axe < 17865
  · have := (retryFaster ok safe h fast).2.2.1
    omega
  omega

end Speedrun.Warps.WorldStore
#print axioms Speedrun.Warps.WorldStore.retryFaster
#print axioms Speedrun.Warps.WorldStore.earlyLoss
#print axioms Speedrun.Warps.WorldStore.retryTight
