import Speedrun.Vine
import Speedrun.WarpEdges
import Speedrun.FreezeSearch
import Speedrun.Drop50
import Speedrun.RoofWitness
import Speedrun.Tunnel

namespace Speedrun.Warps.FourTwo
open Offsets

/-- A movement projection with eleven pushes after impact. Reserve the
first 50 updates for the fall and the last six for braking. -/
private def pos (i : Nat) : Int :=
  let full := 10240 + 640*(i : Int)
  if i ≤ 50 then full - deficit drop i
  else if i ≤ 200 then full - 17632
  else if i ≤ 212 then 120992 + 256*((i : Int)-201)
  else if i ≤ 245 then full - 22112 - deficit release (i-212)
  else if i ≤ 571 then full - 32320
  else full - 32320 - deficit stop (i-571)

private theorem window {pos : Nat → Int} {a k : Nat} {f : Nat → Int}
    (h : ∀ j : Fin k, pos (a+j.val+1) - pos (a+j.val) ≤ min 640 (16*(f j.val/256))) :
    Window pos a k f := fun i hi => h ⟨i,hi⟩

set_option maxHeartbeats 2000000 in
theorem main_witness : Main pos 577 := by
  refine ⟨by decide,window ?_,?_,by decide,
    .camera 132 (.run (.bump (.run .start (b := 200) (v := 112) (by decide) (by decide))
      (b := 212) (t := 245) (v := 132)
      ⟨by decide +kernel,by decide +kernel,by decide,by decide +kernel,
       .inr (.inl ⟨rfl,window ?_⟩)⟩) (by decide) (by decide)) (by decide +kernel),
    window ?_,by decide +kernel⟩
  · decide +kernel
  · have h : ∀ i : Fin 577, pos (i.val+1) ≤ pos i.val + 640 := by decide +kernel
    exact fun i hi => h ⟨i,hi⟩
  · decide +kernel
  · decide +kernel

/-- Sensitivity check. Give the same fast recovery to a seventh
push. This is a displacement trace only, with no controller claim. -/
private def seven (i : Nat) : Int :=
  let full := 10240 + 640*(i : Int)
  if i ≤ 201 then pos i
  else if i ≤ 208 then 120992 + 256*((i : Int)-201)
  else if i ≤ 229 then full - 20576 - deficit recover (i-208)
  else if i ≤ 563 then full - 27264
  else full - 27264 - deficit stop (i-563)

set_option maxHeartbeats 2000000 in
theorem seven_pushes :
    (∃ x, MainFor 7 x 569 ∧ ¬ Main x 569) ∧
    (∃ y v t, Roof.Path y v t 475) ∧
    Card 19 4 (542 + (569+475) + 48 + 27 + 48) 1870 := by
  refine ⟨⟨seven,?_,fun m ↦ by have := Offsets.lower m; omega⟩,
    ⟨_,_,_,Roof.witness⟩,1866,by decide,by decide,by decide⟩
  refine ⟨by decide,window ?_,?_,by decide,
    .camera 132 (.run (.bump (.run .start (b := 200) (v := 112) (by decide) (by decide))
      (b := 208) (t := 229) (v := 132)
      ⟨by decide +kernel,by decide +kernel,by decide,by decide +kernel,
       .inl ⟨by decide,rfl,window ?_⟩⟩) (by decide) (by decide)) (by decide +kernel),
    window ?_,by decide +kernel⟩
  · decide +kernel
  · have h : ∀ i : Fin 569, seven (i.val+1) ≤ seven i.val + 640 := by decide +kernel
    exact fun i hi ↦ h ⟨i,hi⟩
  · decide +kernel
  · decide +kernel

theorem seven_unphysical (v : Nat → Int) (f : Nat → Nat) :
    ¬ Recovery.Trace seven 208 21 v f := by
  intro path
  have impossible : ¬ seven (208+15) - seven 208 ≤ 3312 := by decide +kernel
  exact impossible (thaw path)

/-- Keep arbitrary recovery lengths for the contact search, including
those not yet ruled out by the optimality proof. -/
def Search (ticks count : Nat) (x : Nat → Int) :=
  ∃ a b y v t, FreezeSearch.Room x a count ∧ Roof.Path y v t b ∧ a+b ≤ ticks

/-- An opening trace, when available, reduces the budget without
restricting paths that only satisfy the older displacement window. -/
def Contender (x : Nat → Int) (a b : Nat) :=
  FreezeSearch.Target x a b ∧
    lost x (b+21) ≤ 21616 ∧ (∀ s, Drop.Opening x s → 8176 ≤ lost x a) ∧
    ∀ i < b, x (i+1) ≤ x i + 640

theorem Contender.budget (candidate : Contender x a b) (opening : Drop.Opening x s) :
    lost x (b+21) ≤ lost x a + 13440 := by
  have := candidate.2.2.1 s opening
  have := candidate.2.1
  omega

theorem roomContender (room : FreezeSearch.Room x main count) (short : main ≤ 576) :
    count = 1 ∧ ∃ a b, 50 ≤ a ∧ b+21 ≤ main-6 ∧
      x main/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 ∧
      Contender x a b ∧ ¬ FreezeSearch.Protected x b := by
  obtain ⟨one,a,b,start,finish,target,fail,camera⟩ := FreezeSearch.earlierCamera room short
  have := room.room
  refine ⟨one,a,b,start,finish,camera,⟨target,?_⟩,fail⟩
  have last := charge room.brake
  rw [show deficit stop 6 = 1936 by decide,show main-6+6 = main by omega] at last
  have := room.start
  have := room.pipe
  have := target.2.2.1
  have pre := mono room.cap start (by omega)
  have post := mono room.cap finish (by omega)
  constructor
  · unfold lost at *
    omega
  refine ⟨?_,fun i hi ↦ room.cap i (by omega)⟩
  intro s opening
  have first := opening.cost
  unfold lost at *
  omega

theorem contenderCamera (path : Search ticks count x)
    (card : Card 19 4 (542 + ticks + 48 + 27 + 48) elapsed) (fast : elapsed < 1891) :
    count = 1 ∧ ∃ a b n, 50 ≤ a ∧ b+21 ≤ n-6 ∧ n+475 ≤ ticks ∧
      FreezeSearch.Room x n count ∧ x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 ∧
      Contender x a b ∧ ¬ FreezeSearch.Protected x b := by
  obtain ⟨main,roof,_,_,_,room,exit,time⟩ := path
  obtain ⟨_,grid,lo,hi⟩ := card
  have := Roof.lower exit
  obtain ⟨one,a,b,start,finish,camera,target,fail⟩ := roomContender room (by omega)
  exact ⟨one,a,b,main,start,finish,by omega,room,camera,target,fail⟩

theorem contender (path : Search ticks count x)
    (card : Card 19 4 (542 + ticks + 48 + 27 + 48) elapsed) (fast : elapsed < 1891) :
    count = 1 ∧ ∃ a b, 50 ≤ a ∧ b+21+6+475 ≤ ticks ∧
      Contender x a b ∧ ¬ FreezeSearch.Protected x b := by
  obtain ⟨one,a,b,n,start,finish,time,room,_,target,fail⟩ := contenderCamera path card fast
  have := room.room
  exact ⟨one,a,b,start,by omega,target,fail⟩

theorem threat (path : Search ticks count x)
    (card : Card 19 4 (542 + ticks + 48 + 27 + 48) elapsed) (fast : elapsed < 1891) :
    count = 1 ∧ ∃ a b, 50 ≤ a ∧ b+21+6+475 ≤ ticks ∧
      FreezeSearch.Target x a b ∧ ¬ FreezeSearch.Protected x b := by
  obtain ⟨one,a,b,start,finish,target,fail⟩ := contender path card fast
  exact ⟨one,a,b,start,finish,target.1,fail⟩

def Rooms (ticks : Nat) :=
  (∃ a b x y v t, Main x a ∧ Roof.Path y v t b ∧ a+b ≤ ticks) ∨
  (∃ count x, Search ticks count x ∧
    (count = 1 → ∀ a b, 50 ≤ a → b+21+6+475 ≤ ticks →
      Contender x a b → FreezeSearch.Protected x b)) ∨
  -- Refund the entire intermediate transfer charged by the card.
  WarpEdges.Late (ticks+75) ∨ Vine.Route (ticks+75) ∨ Vine.Direct.Path (ticks+75)

theorem lower (path : Rooms ticks) : 1052 ≤ ticks := by
  rcases path with ⟨a,b,_,_,_,_,main,roof,time⟩ | ⟨count,x,search,safe⟩ | bypass
  case inr.inl =>
    apply Nat.le_of_not_lt
    intro fast
    have card : Card 19 4 (542 + ticks + 48 + 27 + 48) 1870 :=
      ⟨1866,by decide,by omega,by decide⟩
    obtain ⟨one,a,b,start,finish,target,unprotected⟩ := contender search card (by decide)
    exact unprotected (safe one a b start finish target)
  case inr.inr =>
    rcases bypass with late | vine | direct
    · have := WarpEdges.late late
      omega
    · have := Vine.lower vine
      omega
    · have := Vine.Direct.lower direct
      omega
  have := Offsets.lower main
  have := Roof.lower roof
  omega

theorem split (path : Rooms ticks)
    (card : Card 19 4 (542 + ticks + 48 + 27 + 48) elapsed) : 1891 ≤ elapsed := by
  have := lower path
  obtain ⟨_,grid,lo,hi⟩ := card
  omega

theorem attainable (time : 1052 ≤ ticks) : Rooms ticks :=
  .inl ⟨577,475,_,_,_,_,main_witness,Roof.witness,time⟩

theorem tight : Rooms 1052 ∧ Card 19 4 (542 + 1052 + 48 + 27 + 48) 1891 :=
  ⟨attainable (by decide),1887,by decide,by decide,by decide⟩

def Model (ws : List Nat) (axe : Nat) :=
  (Trip 1 ws axe ∨ Path Early 1 ws axe) ∧
  (ws = target → ∃ d : Direct axe, Covered d ∧ Turn.Tunnel d.runOne ∧ Rooms d.runFour)

theorem reference : Model target 17865 :=
  ⟨.inl Warps.reference,fun _ =>
    ⟨referenceSplits,covered_reference,Turn.reference,attainable (by decide)⟩⟩

theorem earlier (model : Model ws axe) (fast : axe < 17865) :
    ws = target ∧ ∃ d : Direct axe, Covered d ∧ Turn.Tunnel d.runOne ∧
      Rooms d.runFour ∧ 15221 + d.last ≤ axe ∧ d.last ≤ 2643 := by
  obtain ⟨graph,direct⟩ := model
  have order := (shortlist graph (fun h => (direct h).nonempty) fast).1
  obtain ⟨d,ok,tunnel,rooms⟩ := direct order
  have := Turn.budget ok tunnel
  have := split rooms d.toEight
  exact ⟨order,d,ok,tunnel,rooms,by omega,by omega⟩

end Speedrun.Warps.FourTwo
#print axioms Speedrun.Warps.FourTwo.seven_unphysical
#print axioms Speedrun.Warps.FourTwo.seven_pushes
#print axioms Speedrun.Warps.FourTwo.threat
#print axioms Speedrun.Warps.FourTwo.tight
#print axioms Speedrun.Warps.FourTwo.reference
#print axioms Speedrun.Warps.FourTwo.earlier
