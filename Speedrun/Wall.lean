import Speedrun.Ceiling
import Speedrun.Scroll
import Speedrun.Mouth
import Speedrun.CastleTurn
import Speedrun.Tunnel

namespace Speedrun.Warps.Wall
open CastleRuns Freeze

/-- Approach the last nonnegative speed backwards through the
walking-speed clamp. The fast reversal uses the same two residual
speed bins as 8-4, but the last 15 moves can start with a clamp. -/
def brake (v : Int) (i : Nat) := (v+416*(14-(i : Int)))/256

def air (lo hi : Int) (t n x : Nat) (pos peak : Int) :=
  Stretch 15 (brake hi) (peak-pos) ∧ t+15+27 ≤ n ∧
  ∃ d, Stretch 27 (back lo) d ∧
    peak - d - 640*((n : Int)-t-42) ≤ (x : Int)

def jump (i : Nat) : Int :=
  let j := (i : Int)+1
  if j ≤ 21 then min 24 (-((208-416*j)/256))
  else -((-6144-456*(j-21))/256)

/-- After the ground skid allow two moves covering up to an eighth
of a pixel back, then a walking-speed jump. -/
def ground (t n x : Nat) (pos peak : Int) :=
  Stretch 17 skid (peak-pos) ∧ t+17+2+32 ≤ n ∧
  ∃ d, Stretch 32 jump d ∧
    peak - 32 - d - 640*((n : Int)-t-51) ≤ (x : Int)

def Route (n : Nat) :=
  ∃ t pos lead peak edge x, Scroll.Approach t pos lead ∧ Mouth.Entry n edge x ∧
    ((edge : Int)+lead)*256 ≤ peak ∧
    (air 0 255 t n x pos peak ∨ air 256 415 t n x pos peak ∨ ground t n x pos peak)

theorem lower (path : Route n) : 1273 ≤ n := by
  by_cases early : n ≤ 1272
  case neg => omega
  obtain ⟨t,pos,lead,peak,edge,x,p,gate,scroll,branches⟩ := path
  obtain ⟨border,mouth⟩ := Mouth.bounds gate early
  have := Scroll.cost p
  rcases branches with ⟨w,time,d,r,pipe⟩ | ⟨w,time,d,r,pipe⟩ | ⟨w,time,d,r,pipe⟩
  · rw [stretch_iff,show span 15 (brake 255) = 2832 by decide] at w
    rw [stretch_iff,show span 27 (back 0) = 9840 by decide] at r
    omega
  · rw [stretch_iff,show span 15 (brake 415) = 2992 by decide] at w
    rw [stretch_iff,show span 27 (back 256) = 9456 by decide] at r
    omega
  · rw [stretch_iff,show span 17 skid = 6448 by decide] at w
    rw [stretch_iff,show span 32 jump = 11424 by decide] at r
    omega

/-- The 30 packed velocities following HappyLee's last wall push. -/
private def speed (i : Nat) : Int :=
  [460,416,416,416,872,1100,1328,1556,1784,2012,2240,2468,2696,2924,3076,
    3380,3684,4140,4292,4748,4900,5356,5508,5964,6116,6572,6800,7028,7256,7484][i]?.getD 0

private def bank (i : Nat) : Int :=
  if i ∈ [3,14,15,16,18,20,22,24] then 152 else 0

private def x : Nat → Int
  | 0 => 687696
  | i+1 => x i + 16*(speed i / 256)

private theorem motion : Recovery x speed bank 304 152 := by
  have bounds : ∀ i : Fin 30, 0 ≤ bank i.val ∧ bank i.val ≤ 152 := by decide +kernel
  have steps : ∀ i : Fin 29, speed (i.val+1) + bank (i.val+1) ≤
      speed i.val + bank i.val + 304 := by decide +kernel
  exact ⟨fun _ _ => rfl,fun i h => bounds ⟨i,h⟩,fun i h => steps ⟨i,h⟩⟩

theorem reference : Route 1280 := by
  refine ⟨1219,750704,128,753664,2816,732352,?_,Mouth.witness (by decide) (by decide),by decide,.inr (.inl
    ⟨stretch_iff.mpr (by decide),by decide,9152,stretch_iff.mpr (by decide),by decide⟩)⟩
  apply Scroll.direct
  exact ⟨1085,685168,2563,x,56560,by decide,by decide +kernel,by decide +kernel,
    .high ⟨14368,stretch_iff.mpr (by decide),by decide,by decide⟩
      (by decide) (by decide) ⟨speed,bank,motion⟩ (by decide)⟩

/-- Permit both wall approaches, the roof and the coin detour. -/
def Tunnel (ticks : Nat) :=
  Route ticks ∨ Ceiling.Route ticks ∨ ∃ n, Travel 640 2550 n ∧ n + 48 + 42 + 52 + 121 ≤ ticks

theorem split (path : Tunnel ticks) (card : Card 19 3 (542 + ticks + 48) elapsed) :
    2037 ≤ elapsed := by
  rcases path with path | roof | detour
  · have := lower path
    obtain ⟨_,grid,lo,hi⟩ := card
    omega
  · have := Ceiling.lower roof
    obtain ⟨_,grid,lo,hi⟩ := card
    omega
  · exact Warps.Turn.split (.inr detour) card

namespace Retimed

/-- Low approach with the tick 1088 edit and an earlier jump.
See tools/wall_sweep.py --verify for the emulator comparison. -/
private def velocity (i : Nat) : Int :=
  [476,684,912,1140,988,1216,1064,1292,1520,1748,1976,2204,2432,2660,2888,
    3116,3344,3572,3800,4028,4256,4484,4712,4940,5168,5396,5624,5852,6080,6308][i]?.getD 0

private def position : Nat → Int
  | 0 => 679600
  | i+1 => position i + 16*(velocity i / 256)

private theorem recovery : Recovery position velocity (fun _ => 0) 228 0 := by
  have steps : ∀ i : Fin 29, velocity (i.val+1) ≤ velocity i.val + 228 := by decide +kernel
  exact ⟨fun _ _ => rfl,fun _ _ => by decide,fun i h => by simpa using steps ⟨i,h⟩⟩

theorem same_bus : Route 1287 ∧ Card 19 3 (542 + 1287 + 48) 2037 := by
  refine ⟨⟨1223,752192,125,755152,2816,732112,?_,Mouth.witness (by decide) (by decide),by decide,.inr (.inl
    ⟨stretch_iff.mpr (by decide),by decide,9136,stretch_iff.mpr (by decide),by decide⟩)⟩,
    2034,by decide,by decide,by decide⟩
  apply Scroll.direct
  exact ⟨1078,677824,2534,position,66992,by decide,by decide +kernel,by decide +kernel,
    .low ⟨14368,stretch_iff.mpr (by decide),by decide,by decide⟩
      (by decide) (by decide) ⟨velocity,_,recovery⟩ (stretch_iff.mpr (by decide))⟩

end Retimed
end Speedrun.Warps.Wall
#print axioms Speedrun.Warps.Wall.Retimed.same_bus
#print axioms Speedrun.Warps.Wall.lower
#print axioms Speedrun.Warps.Wall.reference
