import Speedrun.Continue

namespace Speedrun.Warps.Retry
open Speedrun.Selector

/-- One-based world and level, with the halfway page for each level
in the direct route. -/
inductive Mark : Nat → Nat → Nat → Prop where
  | one : Mark 1 1 5
  | tunnel : Mark 1 2 6
  | four : Mark 4 1 6
  | roof : Mark 4 2 6
  | eight : Mark 8 1 0
  | bullet : Mark 8 2 0
  | hammer : Mark 8 3 0
  | castle : Mark 8 4 0

def select (rom : ROM) (w l : Nat) (camera : Byte) (s : CPU) (test : Byte → Bool) :=
  run rom (.call 0x9212 0x9282) (fun m => test (m 0x75b)) 24 0x91e9
    (((s.store 0x75f (BitVec.ofNat 8 (w-1))).store 0x75c
      (BitVec.ofNat 8 (l-1))).store 0x71a camera)

def Code (rom : ROM) :=
  ∀ {w l p}, Mark w l p → ∀ camera s test, select rom w l camera s test =
    test (if p ≤ camera.toNat then BitVec.ofNat 8 p else 0)

open World11 DrawClock

/-- A failed attempt pays for a fall from below the playfield to
the life-loss threshold and the seven-count lives timer. Omit
all other restart work, including music and checkpoint loading. -/
def Delay (frames : Nat) :=
  ∃ fall phase wait, Travel (5*256) (4*256 - (2*256+5)) fall ∧
    Intro.Expiry phase wait ∧ fall + wait ≤ frames

theorem delay_bound (h : Delay frames) : 229 ≤ frames := by
  obtain ⟨fall,p,n,motion,expiry,time⟩ := h
  have := travel_bound motion
  have := Intro.expires.mp expiry
  omega

/-- Effective horizontal distance excludes free pipe jumps. On a
loss, charge only progress to the camera page. The retained player
may resume after arbitrary intervening play. -/
inductive Attempts (rom : ROM) (w l : Nat) :
    Nat → Nat → Nat → Nat → Nat → Prop where
  | done (move : Travel 640 (goal-start) n) : Attempts rom w l start goal n 0 0
  | loss (s : CPU) (camera page : Byte)
      (code : ∀ test, select rom w l camera s test = test page)
      (move : Travel 640 (256*camera.toNat-start) t)
      (delay : Delay d)
      (rest : Attempts rom w l (256*page.toNat+40) goal n wait k) :
      Attempts rom w l start goal (t+n) (d+wait) (k+1)

theorem progress (safe : Code rom) (mark : Mark w l p)
    (h : Attempts rom w l start goal n wait k) :
    229*k ≤ wait ∧
    256*goal ≤ 256*(max start 40) + 640*n + (if p = 0 then 0 else 10240*k) := by
  induction h with
  | done move =>
    have := travel_bound move
    split <;> omega
  | loss s camera page code move delay rest ih =>
    have chosen := code (fun b => b == page)
    rw [safe mark, beq_self_eq_true] at chosen
    have eq := eq_of_beq chosen
    have dist := travel_bound move
    have := delay_bound delay
    have small : p < 256 := by cases mark <;> decide
    have sel : (if p ≤ camera.toNat then p else 0) = page.toNat := by
      split <;> rename_i cond <;> simp only [cond, ↓reduceIte] at eq <;>
        rw [← eq] <;> simp [Nat.mod_eq_of_lt small]
    split at sel <;> by_cases zero : p = 0 <;> simp only [zero, ↓reduceIte] at * <;> omega


/-- Elapsed frames for an interrupted stage. No synchronisation
constraint on any frame rule. The timer may count failed movement
as well as the final attempt. The bonus allowance permits two extra
display decrements. -/
def flag (timer extra walk transfer card n : Nat) :=
  n + (timer - (Route.drops n + extra)) + walk + transfer + 33 + 107 + card

/-- Each goal is 40 plus the net distance after removing free
transfers. Treat the castle walk as free except on the 1-1 detour.
The underground stages pay the initial entrance once. -/
inductive Path : Interval → Nat → Nat → Nat → (Nat → Nat) → Prop where
  | surface : Path .one 1 1 3152 (flag 401 0 0 0 0)
  | bonus (door : Door walk) (room : Bonus.Room b) :
      Path .one 1 1 (916+3152-2616) (fun n => flag 401 2 walk 263 0 (n+b))
  | tunnel : Path .tunnel 1 2 2816 (fun n => 542+n+48+153)
  | coins : Path .tunnel 1 2 (40+2550) (fun n => 542+n+263+48+153)
  | four : Path .four 4 1 3584 (flag 401 0 0 0 0)
  | fourPipe : Path .four 4 1 (40+3000) (flag 401 2 0 263 0)
  | roof : Path .roof 4 2 (1348+933) (fun n => 542+n+48+27+48+153)
  | eight : Path .eight 8 1 6000 (flag 301 0 0 0 153)
  | eightPipe : Path .eight 8 1 (40+5700) (flag 301 2 0 263 153)
  | bullet : Path .bullet 8 2 3440 (flag 401 0 0 0 153)
  | bulletPipe : Path .bullet 8 2 (40+3200) (flag 401 2 0 263 153)
  | hammer : Path .hammer 8 3 3408 (flag 301 0 0 0 153)

def Interrupted (rom : ROM) (stage : Interval) (frames k : Nat) :=
  ∃ w l goal charge n wait, Path stage w l goal charge ∧
    Attempts rom w l 40 goal n wait k ∧ 0 < k ∧ charge n + wait ≤ frames

/-- A life lost outside 8-3 costs at least one full frame rule. -/
theorem stageLoss (safe : Code rom) (h : Interrupted rom stage frames k) :
    stage.price.ticks + stage.price.missed + (if stage = .hammer then 13 else 21)*k ≤ frames := by
  obtain ⟨w,l,g,c,n,d,path,run,pos,time⟩ := h
  cases path
  case bonus door room =>
    have := door_time door
    have := Bonus.room_time room
    have := progress safe .one run
    simp [flag,Route.drops,Interval.price] at *
    omega
  all_goals
    first
    | have := progress safe .one run
    | have := progress safe .tunnel run
    | have := progress safe .four run
    | have := progress safe .roof run
    | have := progress safe .eight run
    | have := progress safe .bullet run
    | have := progress safe .hammer run
    simp [flag,Route.drops,Interval.price] at *
    omega


theorem extra (safe : Code rom) (h : Interrupted rom stage frames k) :
    stage.price.ticks + stage.price.missed + 13*k ≤ frames := by
  have := stageLoss safe h
  split at this <;> omega

/-- Tight in this relaxation. Lose a life immediately in 8-3,
restart at page zero, cruise, and skip the entire door walk. -/
theorem calibration (safe : Code rom) (s : CPU) : Interrupted rom .hammer 2114 1 := by
  refine ⟨8,3,3408,_,1348,229,.hammer,?_,by decide,by decide⟩
  have delay : Delay 229 :=
    ⟨102,0,127,cruise (by decide),Intro.expires.mpr (by decide),by decide⟩
  exact .loss (start := 40) (goal := 3408) (n := 1348) (t := 0) s 0 0 (safe .hammer 0 s) (cruise (by decide)) delay
    (.done (cruise (by decide)))

inductive Schedule (rom : ROM) : List Interval → Nat → Nat → Prop where
  | nil : Schedule rom [] 0 0
  | ordinary (part : Project x stage) (rest : Schedule rom ss n k) :
      Schedule rom (stage::ss) (x.ticks+x.missed+n) k
  | retry (part : Interrupted rom stage t j) (rest : Schedule rom ss n k) :
      Schedule rom (stage::ss) (t+n) (j+k)

theorem embed (rom : ROM) (h : Timed xs ss) :
    Schedule rom ss ((sum xs).ticks + (sum xs).missed) 0 := by
  induction h with
  | nil => exact .nil
  | cons part _ ih =>
    simp only [sum,Charge.plus]
    simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using Schedule.ordinary part ih

theorem bound (safe : Code rom) (h : Schedule rom ss frames k) :
    (sum (ss.map Interval.price)).ticks + (sum (ss.map Interval.price)).missed +
      13*k ≤ frames := by
  induction h with
  | nil => decide
  | ordinary part _ ih =>
    have := price_bound part
    simp only [sum,List.map,Charge.plus,Charge.pays] at *
    omega
  | retry part _ ih =>
    have := extra safe part
    simp only [sum,List.map,Charge.plus]
    omega

theorem withoutHammer (safe : Code rom) (h : Schedule rom ss frames k)
    (other : Interval.hammer ∉ ss) :
    (sum (ss.map Interval.price)).ticks + (sum (ss.map Interval.price)).missed +
      21*k ≤ frames := by
  induction h with
  | nil => decide
  | ordinary part _ ih =>
    simp at other
    have := ih other.2
    have := price_bound part
    simp only [sum,List.map,Charge.plus,Charge.pays] at *
    omega
  | retry part _ ih =>
    simp at other
    have := ih other.2
    have penalty := stageLoss safe part
    rw [ite_eq_right (Ne.symm other.1)] at penalty
    simp only [sum,List.map,Charge.plus]
    omega

/-- After any losses in 8-4 the last castle attempt begins at page
zero. Charge the fall and timer for each earlier life. -/
def Direct (rom : ROM) (castle : Nat → Prop) (frames k : Nat) :=
  ∃ n j t wait losses last, Schedule rom course n j ∧
    Attempts rom 8 4 40 40 t wait losses ∧ castle last ∧
    3+n+t+wait+last ≤ frames ∧ k = j+losses

theorem regular (rom : ROM) (h : AnyPercent.Intervals castle frames) :
    Direct rom castle frames 0 := by
  obtain ⟨e,m,last,⟨xs,legs,total⟩,endRun,time⟩ := h
  have path := embed rom legs
  rw [total] at path
  exact ⟨e+m,0,0,0,0,last,path,.done (cruise (by decide)),endRun,by omega,rfl⟩

theorem lower (safe : Code rom) (h : Direct rom AnyPercent.CastleRoute frames k) :
    17865 + 13*k ≤ frames := by
  obtain ⟨n,j,t,wait,losses,last,path,attempts,⟨_,journey⟩,time,count⟩ := h
  have price : 15218 + 13*j ≤ n := bound safe path
  have := progress safe .castle attempts
  have final : 2644 ≤ last := CastlePath.lower journey
  omega

end Speedrun.Warps.Retry
