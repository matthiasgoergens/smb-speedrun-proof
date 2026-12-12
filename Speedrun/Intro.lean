import Speedrun.WholeRun

namespace Speedrun.Warps.Intro

open NES

/-- Whole task calls, omitting waits. The title ends when the menu
can first read Start. The normal game screen stops at task 7 until
the lives timer expires. Columns is the byte before DEC at $86f1. -/
structure Screen where
  modeTask : Nat
  task : Nat
  columns : Nat
  engine : Nat
  deriving DecidableEq

def initial : Screen := ⟨0,0,0,0⟩
def armed : Screen := ⟨1,7,11,0⟩
def expired : Screen := ⟨1,8,11,0⟩

def Screen.step (title : Bool) (s : Screen) : Screen :=
  match s.modeTask with
  | 0 => ⟨1,0,11,0⟩
  | 1 =>
    match s.task with
    | 4 => {s with task := 6}
    | 6 => {s with task := if title then 8 else 7}
    | 7 => s
    | 8 => if s.columns = 0 then {s with task := 9, columns := 255}
           else {s with columns := s.columns - 1}
    | t => if t = (if title then 14 else 12) then {s with modeTask := 2}
           else {s with task := t+1}
  | 2 => {s with modeTask := 3}
  | _ => {s with engine := if s.engine = 0 then 7 else 8}

def after (title : Bool) (start : Screen) : Nat → Screen
  | 0 => start
  | n+1 => (after title start n).step title

def Menu (n : Nat) := (after true initial n).modeTask = 3
def Display (n : Nat) := after false initial n = armed
def Control (n : Nat) := (after false expired n).engine = 8

theorem menu_time (h : Menu n) : 26 ≤ n := by
  have table : ∀ i : Fin 26, (after true initial i.val).modeTask ≠ 3 := by decide +kernel
  exact Nat.le_of_not_gt (fun lt => table ⟨n,lt⟩ h)

theorem display_time (h : Display n) : 7 ≤ n := by
  have table : ∀ i : Fin 7, after false initial i.val ≠ armed := by decide +kernel
  exact Nat.le_of_not_gt (fun lt => table ⟨n,lt⟩ h)

theorem control_time (h : Control n) : 19 ≤ n := by
  have table : ∀ i : Fin 19, (after false expired i.val).engine ≠ 8 := by decide +kernel
  exact Nat.le_of_not_gt (fun lt => table ⟨n,lt⟩ h)

/-- Phase counts enabled ticks from the start of the interval.
Read the countdown immediately before the task reloads it. -/
def Expiry (phase n : Nat) :=
  ((⟨phase,7⟩ : IntervalTimer).advance 20 n).count = 0

theorem expires : Expiry phase n ↔ phase + 127 ≤ n := by
  have zero (t : IntervalTimer) : t.count = 0 ↔ t.wait 20 = 0 := by
    unfold IntervalTimer.wait
    split <;> omega
  unfold Expiry
  rw [zero,IntervalTimer.advance_wait]
  simp [IntervalTimer.wait]
  omega

/-- Launch counts ticks through the load request. Delays can occur
before arming, while waiting or after expiry. -/
def Visit (start launch ticks : Nat) :=
  ∃ setup phase wait tail, Display setup ∧ phase < 21 ∧
    (launch + setup + phase) % 21 = start ∧ Expiry phase wait ∧
    Control tail ∧ launch + setup + wait + tail ≤ ticks

theorem grid (h : Visit start launch ticks) :
    ∃ bus, (bus+1)%21 = start ∧ launch + 153 ≤ bus ∧ bus ≤ ticks := by
  obtain ⟨a,p,w,t,s,_,ph,clock,c,time⟩ := h
  have := display_time s
  have := control_time c
  have := expires.mp clock
  exact ⟨launch+a+p+127+19,by omega,by omega,by omega⟩

/-- One missed rotation at the new area, the other charges in
the preceding gameplay. -/
def Loading (phase lag before ticks : Nat) :=
  ∃ launch, before + 1 ≤ launch + lag ∧ Visit phase launch ticks

theorem card (h : Loading phase lag before ticks) :
    Card phase lag before (ticks+lag) := by
  obtain ⟨launch,pre,v⟩ := h
  obtain ⟨bus,g,a,b⟩ := grid v
  exact ⟨bus,g,by omega,by omega⟩

theorem of_card (limit : lag ≤ before+1) (h : Card phase lag before (ticks+lag)) :
    Loading phase lag before ticks := by
  obtain ⟨bus,g,a,b⟩ := h
  refine ⟨bus-153,by omega,7,0,127,19,rfl,by decide,by omega,expires.mpr ?_,rfl,?_⟩ <;> omega

/-- The title initialisation runs two memory clears in the same
masked interval. The second edge and its vblank must both pass. -/
def TitleMasked (missed : Nat) :=
  ∃ start second blank enable : Nat, second ≤ 2 * AreaClear.period ∧
    blank ≤ second + 2274 ∧ start + 2 * AreaClear.routine ≤ enable ∧
    (second < enable → blank < enable → 2 ≤ missed)

theorem title_loss (h : TitleMasked missed) : 2 ≤ missed := by
  obtain ⟨_,_,_,_,edge,vblank,len,loss⟩ := h
  rw [AreaClear.exact_cost] at len
  unfold AreaClear.period at edge
  apply loss <;> omega

def Boot (ticks missed : Nat) :=
  ∃ menu launch title game, Menu menu ∧ menu < launch ∧ Visit 0 launch ticks ∧
    TitleMasked title ∧ World11.Transfer.Masked game ∧ title + game ≤ missed

theorem bound (h : Boot ticks missed) : 188 ≤ ticks ∧ 3 ≤ missed := by
  obtain ⟨n,l,t,g,ready,press,visit,title,game,paid⟩ := h
  have := menu_time ready
  have := title_loss title
  obtain ⟨bus,ph,lo,hi⟩ := grid visit
  obtain ⟨start,next,blank,enable,period,len,work,loss⟩ := game
  have edge := AreaClear.missed_edge start next blank enable period len work
  have := loss edge.1 edge.2
  omega

theorem pulse (early : 27 ≤ launch) (late : launch ≤ 35) :
    Visit 0 launch 188 := by
  refine ⟨7,35-launch,162-launch,19,rfl,by omega,by omega,expires.mpr ?_,rfl,?_⟩ <;> omega

theorem late (h : Visit 0 launch ticks) (after : 35 < launch) : 209 ≤ ticks := by
  obtain ⟨bus,ph,lo,hi⟩ := grid h
  omega

theorem reference : Boot 188 3 :=
  ⟨26,35,2,1,rfl,by decide,pulse (by decide) (by decide),
    ⟨0,59562,61836,67320,by decide,by decide,by rw [AreaClear.exact_cost]; decide,
      fun _ _ => by decide⟩,World11.Transfer.one_stall,by decide⟩

end Speedrun.Warps.Intro
#print axioms Speedrun.Warps.Intro.bound
#print axioms Speedrun.Warps.Intro.reference
#print axioms Speedrun.Warps.Intro.card
#print axioms Speedrun.Warps.Intro.pulse
#print axioms Speedrun.Warps.Intro.late
