import Speedrun.AutoPipe
import Speedrun.Wall
import Speedrun.FourTwo

namespace Speedrun.Warps.DrawClock
open World11

/-- Charge disjoint masked edges for transfers. Additional missed
shifts may be unrelated to a clear. -/
inductive Clears : Nat → Nat → Prop where
  | none : Clears 0 m
  | one (prev : Clears k m) (clear : World11.Transfer.Masked lag) :
      Clears (k+1) (m+lag)

theorem lost (h : Clears k m) : k ≤ m := by
  induction h with
  | none => omega
  | one _ clear ih =>
    obtain ⟨start,next,blank,enable,period,len,work,miss⟩ := clear
    have edge := NES.AreaClear.missed_edge start next blank enable period len work
    have := miss edge.1 edge.2
    omega

theorem exactClears (n : Nat) : Clears n n := by
  induction n with
  | zero => exact .none
  | succ _ ih => exact .one ih Transfer.one_stall

/-- Actual enabled ticks and missed rotations between two boundaries.
Optional delays can be charged to either adjoining interval. -/
structure Charge where
  ticks : Nat
  missed : Nat

def Charge.plus (x y : Charge) : Charge :=
  ⟨x.ticks + y.ticks,x.missed + y.missed⟩

def Charge.pays (x y : Charge) := y.ticks ≤ x.ticks ∧ y.missed ≤ x.missed

inductive Interval where
  | boot | one | tunnel | four | roof | eight | bullet | hammer
  deriving DecidableEq

open Interval

def Interval.price : Interval → Charge
  | boot => ⟨188,3⟩
  | one => ⟨1746,2⟩
  | tunnel => ⟨2034,3⟩
  | four => ⟨2061,0⟩
  | roof => ⟨1887,4⟩
  | eight => ⟨3045,1⟩
  | bullet => ⟨2142,1⟩
  | hammer => ⟨2100,1⟩

/-- Use the enabled part of the card witness. The lag allowance
must be backed by separate masked loads in this interval. -/
def ticket (x : Charge) (phase lag before : Nat) :=
  Clears lag x.missed ∧ Intro.Loading phase lag before x.ticks

/-- A surface opening has no mandatory underground loads. Even giving
it free castle movement leaves too many active ticks to tie. -/
def outside (ticks : Nat) :=
  ∃ n spent active stalls, Surface 3152 n ∧ Route.Room n spent ∧
    n + (401 - spent) + 33 ≤ active ∧ Route.Exit active stalls (194 + ticks)

theorem outside_late (path : outside ticks) : 1748 < ticks := by
  obtain ⟨n,spent,active,stalls,move,timer,seq,exit⟩ := path
  have distance := surface_bound move (by decide)
  have charge := Route.room_drops timer
  unfold Route.drops at charge
  obtain ⟨phase,post,pre,tail,time⟩ := exit.runs
  have grid := Route.phase_grid pre
  have delay := tail.potential (fun s => s.remaining 20) (by
    intro s t step
    obtain ⟨e,u,m,rfl⟩ := step
    exact s.tick_remaining 20 e u m)
  simp [NES.FlagExit.remaining,NES.IntervalTimer.wait] at delay
  omega

def UndergroundEntry (n : Nat) := Intro.Auto.Path n ∨ Intro.Pipe.Path n

def Project (x : Charge) : Interval → Prop
  | boot => Intro.Boot x.ticks x.missed
  | one => outside x.ticks ∨
      (Clears 2 x.missed ∧ ∃ load, NormalRoute load ∧ load ≤ 194 + x.ticks + 2)
  | tunnel => ∃ a n, UndergroundEntry a ∧ Wall.Tunnel n ∧ ticket x 19 3 (a+n+48)
  | four => ∃ n, SmallCastle 3584 3000 401 n ∧ n ≤ x.ticks
  | roof => ∃ a n, UndergroundEntry a ∧ FourTwo.Rooms n ∧ ticket x 19 4 (a+n+48+27+48)
  | eight => ∃ n, SmallCastle 6000 5700 301 n ∧ ticket x 1 1 n
  | bullet => ∃ grab door n, Bullet.End grab door n ∧ ticket x 1 1 n
  | hammer => ∃ grab door n, Hammer.End grab door ∧ Finish 301 grab door n ∧ ticket x 1 1 n

private theorem reduceIntro (introPath : UndergroundEntry a)
    (h : Intro.Loading p lag (a+rest) ticks) : Card p lag (542+rest) (ticks+lag) := by
  have : 542 ≤ a := introPath.elim Intro.Auto.lower Intro.Pipe.lower
  obtain ⟨bus,g,lo,hi⟩ := Intro.card h
  exact ⟨bus,g,by omega,hi⟩

theorem price_bound (h : Project x stage) :
    x.pays stage.price ∨ stage.price.ticks + stage.price.missed < x.ticks := by
  cases stage <;> simp only [Project,Charge.pays,Interval.price] at *
  · exact .inl (Intro.bound h)
  · rcases h with path | ⟨clears,n,route,time⟩
    · exact .inr (outside_late path)
    have := normal_optimal.2 _ route
    exact .inl ⟨by omega,lost clears⟩
  · obtain ⟨a,n,introPath,path,clears,card⟩ := h
    simp only [Nat.add_assoc] at card
    have := Wall.split path (by simpa only [Nat.add_assoc] using reduceIntro introPath card)
    exact .inl ⟨by omega,lost clears⟩
  · obtain ⟨n,path,time⟩ := h
    exact .inl ⟨Nat.le_trans (four_one path) time,Nat.zero_le _⟩
  · obtain ⟨a,n,introPath,path,clears,card⟩ := h
    simp only [Nat.add_assoc] at card
    have := FourTwo.split path (by simpa only [Nat.add_assoc] using reduceIntro introPath card)
    exact .inl ⟨by omega,lost clears⟩
  · obtain ⟨n,path,clears,visit⟩ := h
    obtain ⟨_,grid,lo,hi⟩ := Intro.card visit
    have := eight_one path
    exact .inl ⟨by omega,lost clears⟩
  · obtain ⟨_,_,_,path,clears,visit⟩ := h
    obtain ⟨_,grid,lo,hi⟩ := Intro.card visit
    have := Bullet.lower path
    exact .inl ⟨by omega,lost clears⟩
  · obtain ⟨_,_,_,path,finish,clears,visit⟩ := h
    obtain ⟨_,grid,lo,hi⟩ := Intro.card visit
    have := Hammer.no_improvement path finish
    exact .inl ⟨by omega,lost clears⟩

def course := [boot,one,tunnel,four,roof,eight,bullet,hammer]

def sum : List Charge → Charge
  | [] => ⟨0,0⟩
  | x::xs => x.plus (sum xs)

inductive Timed : List Charge → List Interval → Prop where
  | nil : Timed [] []
  | cons (part : Project x stage) (rest : Timed xs ss) : Timed (x::xs) (stage::ss)

theorem audit (h : Timed xs ss) :
    xs = ss.map Interval.price ∨
      (sum (ss.map Interval.price)).ticks + (sum (ss.map Interval.price)).missed <
        (sum xs).ticks + (sum xs).missed := by
  induction h with
  | nil => exact .inl rfl
  | @cons x s xs ss part _ ih =>
    have bound := price_bound part
    simp only [List.map,sum,Charge.plus,List.cons.injEq]
    unfold Charge.pays at bound
    by_cases a : x = s.price
    · subst x
      rcases ih with rfl | late
      · exact .inl ⟨rfl,rfl⟩
      exact .inr (by omega)
    right
    have neq : x.ticks ≠ s.price.ticks ∨ x.missed ≠ s.price.missed := by
      cases x
      cases h : s.price
      rw [h] at a
      simp_all
      omega
    rcases ih with rfl | late <;> omega

def Ledger (e m : Nat) :=
  ∃ xs, Timed xs course ∧ sum xs = ⟨e,m⟩

theorem budget (h : Ledger e m) :
    (e = 15203 ∧ m = 15) ∨ 15218 < e+m := by
  obtain ⟨xs,legs,time⟩ := h
  have total : sum (course.map Interval.price) = ⟨15203,15⟩ := rfl
  rcases audit legs with rfl | late
  · rw [total] at time
    cases time
    exact .inl ⟨rfl,rfl⟩
  rw [total,time] at late
  exact .inr late

theorem witness : Ledger 15203 15 := by
  refine ⟨course.map Interval.price,?_,rfl⟩
  exact .cons Intro.reference
    (.cons (.inr ⟨exactClears 2,_,normal_optimal.1,by decide⟩)
    (.cons ⟨542,_,.inl Intro.Auto.reference,.inl Wall.reference,exactClears 3,
      1868,by decide,7,13,140,19,rfl,by decide,by decide,Intro.expires.mpr (by decide),rfl,by decide⟩
    (.cons ⟨_,four_one_optimal.1,by decide⟩
    (.cons ⟨542,1064,.inl Intro.Auto.reference,FourTwo.attainable (by decide),exactClears 4,
      1726,by decide,7,8,135,19,rfl,by decide,by decide,Intro.expires.mpr (by decide),rfl,by decide⟩
    (.cons ⟨_,eight_one_optimal.1,exactClears 1,
      2880,by decide,7,12,139,19,rfl,by decide,by decide,Intro.expires.mpr (by decide),rfl,by decide⟩
    (.cons ⟨_,_,_,Bullet.reference,exactClears 1,
      1977,by decide,7,12,139,19,rfl,by decide,by decide,Intro.expires.mpr (by decide),rfl,by decide⟩
    (.cons ⟨_,_,1935,Hammer.reference,⟨1817,0,by decide,Route.prompt 1817⟩,
      exactClears 1,
      1935,by decide,7,12,139,19,rfl,by decide,by decide,Intro.expires.mpr (by decide),rfl,by decide⟩ .nil)))))))

end Speedrun.Warps.DrawClock
#print axioms Speedrun.Warps.DrawClock.audit
#print axioms Speedrun.Warps.DrawClock.budget
#print axioms Speedrun.Warps.DrawClock.witness
