import Speedrun.Turn
import Speedrun.Warps

namespace Speedrun.Warps.Turn

/-- Permit any post-wall checkpoint, including a different one per run.
The other branch charges only the exterior travel of a coin detour. -/
def Tunnel (ticks : Nat) :=
  (∃ t n lead x v, t+n ≤ ticks ∧ Route n lead x v ∧ 94784 ≤ loss t lead (x 0)) ∨
  ∃ n, Travel 640 2550 n ∧ n + 48 + 42 + 52 + 121 ≤ ticks

theorem lower (path : Tunnel ticks) : 1273 ≤ ticks := by
  rcases path with ⟨t,n,lead,x,v,time,route,bound⟩ | ⟨n,move,time⟩
  · by_cases early : ticks ≤ 1272
    case neg => omega
    have := threshold route (t := t) (by omega)
    omega
  · have := travel_bound move
    omega

theorem split (path : Tunnel ticks) (card : Card 19 3 (542 + ticks + 48) elapsed) :
    2037 ≤ elapsed := by
  have := lower path
  obtain ⟨_,grid,lo,hi⟩ := card
  omega

/-- An optimistic skid from the reference checkpoint. Spend nine
ticks braking, reset immediately, then accelerate left at 456. -/
private def speed (i : Nat) : Int :=
  if i ≤ 60 then 10240 else if i ≤ 69 then 2815 + 456*(69-(i : Int))
  else max (-10240) (-456*((i : Int)-69))

private def pos : Nat → Int
  | 0 => 712944
  | i+1 => pos i + 16*(speed (i+1)/256)

set_option maxHeartbeats 1000000 in
private theorem witness : Route 113 128 pos speed := by
  have checks : ∀ j : Fin 113, let i := j.val
      (-40 ≤ speed (i+1)/256 ∧ speed (i+1)/256 ≤ 40) ∧
      (speed (i+1) < 6144 → speed i ≤ max 2815 (speed (i+1)+456)) ∧
      min 0 (speed i) - 456 ≤ speed (i+1) := by decide +kernel
  exact ⟨⟨fun _ _ => rfl,fun i h => (checks ⟨i,h⟩).1,
          fun i h => (checks ⟨i,h⟩).2.1,fun i h => (checks ⟨i,h⟩).2.2⟩,
    by decide, by decide, ⟨69,by decide,by decide +kernel,by decide,by decide⟩,
    by decide +kernel⟩

theorem tight : Tunnel 1273 ∧ Card 19 3 (542 + 1273 + 48) 2037 :=
  ⟨.inl ⟨1160,113,128,pos,speed,by decide,witness,by decide⟩,
    2034,by decide,by decide,by decide⟩

theorem reference : Tunnel referenceSplits.runOne :=
  .inl ⟨1160,113,128,pos,speed,by decide,witness,by decide⟩

theorem budget {d : Direct axe} (ok : Covered d) (path : Tunnel d.runOne) :
    13330 + d.warpFour + d.last ≤ axe := by
  have := remaining_budget ok
  have := split path d.toFour
  omega

theorem remaining {d : Direct axe} (ok : Covered d) (path : Tunnel d.runOne)
    (early : axe < 17865) :
    d.warpFour + d.last ≤ 4534 ∧ (d.runFour ≤ 1051 ∨ d.last ≤ 2643) := by
  have := budget ok path
  obtain ⟨_,grid,lo,hi⟩ := d.toEight
  omega

end Speedrun.Warps.Turn
#print axioms Speedrun.Warps.Turn.tight
#print axioms Speedrun.Warps.Turn.reference
#print axioms Speedrun.Warps.Turn.remaining
