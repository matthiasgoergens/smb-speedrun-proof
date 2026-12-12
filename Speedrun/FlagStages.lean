import Speedrun.WorldCosts
import Speedrun.Slide

namespace Speedrun.Warps
open World11 World11.Route World11.Castle

/-- Start at first control with phase one. Reuse the 1-1 exit
clock by shifting its origin back to the frame-194 convention. -/
def Finish (timer ticks walk elapsed : Nat) :=
  ∃ active stalls, ticks + walk + (timer - drops ticks) + 33 ≤ active ∧
    Exit active stalls (194 + elapsed)

theorem finish_grid (endSeq : Finish timer ticks walk elapsed) :
    ∃ bus : Nat, bus % 21 = 1 ∧ bus + 107 ≤ elapsed ∧
      ticks + walk + (timer - drops ticks) + 33 ≤ bus := by
  obtain ⟨active,stalls,arm,⟨phase,post,pre,tail,eq⟩⟩ := endSeq
  have grid := phase_grid pre
  have delay := tail.potential (fun s => s.remaining 20) (by
    intro s t step
    obtain ⟨e,u,m,rfl⟩ := step
    exact s.tick_remaining 20 e u m)
  simp [NES.FlagExit.remaining,NES.IntervalTimer.wait] at delay
  exact ⟨active+phase,grid.1,by omega,by omega⟩

/-- Pole threshold in pixels. Charge no time for gaining height. -/
def Surface (pole ticks : Nat) :=
  ∃ path : Nat → Dash.Sample, (path 0).x ≤ 10240 ∧ (path 0).v ≤ 0 ∧
    (∀ k < ticks, Dash.Step k (path k) (path (k+1))) ∧
    (pole : Int) * 256 ≤ (path ticks).x

theorem surface_bound (run : Surface pole ticks) (far : 916 ≤ pole) :
    (pole : Int) * 256 ≤ 20016 + 640 * ((ticks : Int) - 32) := by
  obtain ⟨path,start,rest,steps,endPos⟩ := run
  have long := Dash.pipe_bound path ticks start rest steps (by omega)
  have pos := (Dash.bound path ticks start rest steps).1
  have tail := Dash.tail (ticks - 32)
  rw [show 32 + (ticks - 32) = ticks by omega] at tail
  omega

/-- Ordinary instant release or a slide with two side changes.
Use the same geometry relative to the pole as the small 1-1 castle. -/
def Door (walk : Nat) :=
  (∃ h : History, h.atDoor walk) ∨
  ∃ y dummy n finish tail, y < 162*256 ∧ dummy < 256 ∧
    Runs Slide.Tick n (Slide.grab y dummy) finish ∧ finish.released = true ∧
    Slide.Dismount tail ∧ n + tail ≤ walk

theorem door_time (h : Door walk) : 125 ≤ walk := by
  rcases h with ⟨s,done⟩ | ⟨_,_,_,_,_,high,byte,run,done,walked,clock⟩
  · exact s.minimum done
  · have := Slide.slide_time run high byte done
    have := Slide.dismount_time walked
    omega

/-- For a bonus detour omit all horizontal travel inside the bonus.
Allow 52 ticks for the exit pipe and two extra timer drops. -/
def Pipe (pixels timer walk elapsed : Nat) :=
  ∃ n active stalls, Travel 640 pixels n ∧
    n + (48+42+52+121) + walk + (timer - (drops n + 2)) + 33 ≤ active ∧
    Exit active stalls (194 + elapsed)

private theorem pipe_bound (run : Pipe pixels timer walk elapsed) :
    ∃ n, pixels * 256 ≤ 640*n ∧
      n + 263 + walk + (timer - (drops n + 2)) + 33 + 107 ≤ elapsed := by
  obtain ⟨n,active,stalls,move,seq,exit⟩ := run
  have h : Finish (timer-2) n (263+walk) elapsed := by
    exact ⟨active,stalls,by omega,exit⟩
  obtain ⟨bus,_,time,cost⟩ := finish_grid h
  exact ⟨n, travel_bound move, by omega⟩

def SmallCastle (pole pixels timer elapsed : Nat) :=
  ∃ walk, Door walk ∧
    ((∃ n, Surface pole n ∧ Finish timer n walk elapsed) ∨ Pipe pixels timer walk elapsed)

theorem four_one (run : SmallCastle 3584 3000 401 elapsed) : 2061 ≤ elapsed := by
  obtain ⟨walk,door,⟨n,path,finish⟩ | pipe⟩ := run
  · have := door_time door
    have := surface_bound path (by decide)
    obtain ⟨bus,phase,time,cost⟩ := finish_grid finish
    unfold drops at cost
    omega
  · have := door_time door
    obtain ⟨n,dist,time⟩ := pipe_bound pipe
    unfold drops at time
    omega

theorem eight_one (run : SmallCastle 6000 5700 301 elapsed) : 2880 ≤ elapsed := by
  obtain ⟨walk,door,⟨n,path,finish⟩ | pipe⟩ := run
  · have := door_time door
    have := surface_bound path (by decide)
    obtain ⟨bus,phase,time,cost⟩ := finish_grid finish
    unfold drops at cost
    omega
  · have := door_time door
    obtain ⟨n,dist,time⟩ := pipe_bound pipe
    unfold drops at time
    omega

end Speedrun.Warps
#print axioms Speedrun.Warps.four_one
#print axioms Speedrun.Warps.eight_one

namespace Speedrun.Warps
open World11 World11.Route

/-- An 8-2 improvement needs a short finish such as the displaced
grab. A bonus detour is too slow even with no walk. -/
theorem eight_two
    (run : (Surface 3440 n ∧ Finish 401 n walk elapsed) ∨ Pipe 3200 401 walk elapsed)
    (better : elapsed < 1977) : Surface 3440 n ∧ n + walk ≤ 1477 ∧ walk ≤ 96 := by
  rcases run with ⟨path,finish⟩ | pipe
  · have := surface_bound path (by decide)
    obtain ⟨bus,phase,time,cost⟩ := finish_grid finish
    unfold drops at cost
    exact ⟨path,by omega,by omega⟩
  · obtain ⟨k,dist,time⟩ := pipe_bound pipe
    unfold drops at time
    omega

/-- Include all post-grab time before conversion in walk. Fireworks
may also be charged here if they delay arming the flag timer. -/
theorem eight_three (path : Surface 3408 n) (finish : Finish 301 n walk elapsed)
    (better : elapsed < 1935) : walk ≤ 166 ∧ (125 ≤ walk → n ≤ 1407) := by
  have := surface_bound path (by decide)
  obtain ⟨bus,phase,time,cost⟩ := finish_grid finish
  unfold drops at cost
  omega

end Speedrun.Warps
#print axioms Speedrun.Warps.eight_two
#print axioms Speedrun.Warps.eight_three
