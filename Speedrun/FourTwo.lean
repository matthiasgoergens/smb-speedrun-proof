import Speedrun.Vine
import Speedrun.WarpEdges
import Speedrun.Offsets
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

private theorem window {a k : Nat} {f : Nat → Int}
    (h : ∀ j : Fin k, pos (a+j.val+1) - pos (a+j.val) ≤ min 640 (16*(f j.val/256))) :
    Window pos a k f := fun i hi => h ⟨i,hi⟩

set_option maxHeartbeats 2000000 in
theorem main_witness : Main pos 577 := by
  refine ⟨by decide,window ?_,?_,by decide,
    .camera 132 (.run (.bump (.run .start (b := 200) (v := 112) (by decide) (by decide))
      (b := 212) (t := 245) (v := 132)
      ⟨by decide +kernel,by decide +kernel,by decide,by decide +kernel,
       .inr ⟨rfl,window ?_⟩⟩) (by decide) (by decide)) (by decide +kernel),
    window ?_,by decide +kernel⟩
  · decide +kernel
  · have h : ∀ i : Fin 577, pos (i.val+1) ≤ pos i.val + 640 := by decide +kernel
    exact fun i hi => h ⟨i,hi⟩
  · decide +kernel
  · decide +kernel

def Rooms (ticks : Nat) :=
  (∃ a b x y v t, Main x a ∧ Roof.Path y v t b ∧ a+b ≤ ticks) ∨
  -- Refund the entire intermediate transfer charged by the card.
  WarpEdges.Late (ticks+75) ∨ Vine.Route (ticks+75) ∨ Vine.Direct.Path (ticks+75)

theorem lower (path : Rooms ticks) : 1052 ≤ ticks := by
  rcases path with ⟨a,b,_,_,_,_,main,roof,time⟩ | bypass
  case inr =>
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
#print axioms Speedrun.Warps.FourTwo.tight
#print axioms Speedrun.Warps.FourTwo.reference
#print axioms Speedrun.Warps.FourTwo.earlier
