import Speedrun.Maze
import Speedrun.Intro

namespace Speedrun.Warps.LateWorlds
open WorldThree WarpGate

structure Pair where
  third : StageData
  castle : StageData

def Pair.Valid (p : Pair) (flag axe : Nat) :=
  Match p.third 65 flag ∧ Match p.castle 66 axe

structure Layout where
  five : Pair
  six : Pair
  seven : Pair

def Valid (l : Layout) :=
  l.five.Valid 152 141 ∧ l.six.Valid 167 141 ∧ l.seven.Valid 225 205

/-- Any arrival phase on each lives screen. Ignore the first
two stages, finishing sequences and timer conversions. Movement
can stop when the parser first reaches each marker. -/
def VisitVia (world : Nat) (p : Pair) (axe : Nat → Prop) (credit frames : Nat) :=
  ∃ a b pixels n s t x y,
    ClearFor world p.third 65 a ∧ axe b ∧
    a+b ≤ pixels+credit ∧ Travel 640 pixels n ∧
    Intro.Visit s 0 x ∧ Intro.Visit t 0 y ∧ n+x+y ≤ frames

abbrev Visit (world : Nat) (p : Pair) := VisitVia world p (ClearFor world p.castle 66)

theorem throughMaze (ok : Valid l) (code : Maze.Code rom l.seven.castle)
    (h : VisitVia 7 l.seven (Maze.Clear rom l.seven.castle) credit n) :
    Visit 7 l.seven credit n := by
  obtain ⟨a,b,pixels,t,s,u,x,y,first,last,rest⟩ := h
  exact ⟨a,b,pixels,t,s,u,x,y,first,Maze.project code ok.2.2.2 last,rest⟩

theorem from_frames (flag : ClearFor w p.third 65 a) (axe : ClearFor w p.castle 66 b)
    (first : Track a i e) (second : Track b j f) (budget : e+f ≤ 254*256)
    (enter : Intro.Visit s 0 x) (castle : Intro.Visit t 0 y)
    (clock : i+j+x+y ≤ frames) : Visit w p 256 frames := by
  have := track_bound first
  have := track_bound second
  exact ⟨a,b,a+b-256,i+j,s,t,x,y,flag,axe,by omega,cruise (by omega),enter,castle,clock⟩

/-- The first column of a two-column batch already requires
payment for the second. -/
private theorem marker (ok : Match room code c) (h : ClearFor w room code edge) :
    32*(c/2+1) ≤ edge+384 := by
  unfold ClearFor at h
  rw [ok.1,ok.2] at h
  rcases h with ⟨col,mem,r,t,meter,task⟩ | ⟨_,bad⟩
  · simp at mem
    have := paid meter
    have := aligned meter
    omega
  contradiction

theorem lower {flag : Nat} (ok : Pair.Valid p flag axe) (v : Visit w p credit frames) :
    2*(32*(flag/2+1)+32*(axe/2+1)) + 5*306 ≤ 5*frames + 2*(768+credit) := by
  obtain ⟨a,b,pixels,n,s,t,x,y,f,z,dist,motion,u,v,clock⟩ := v
  have := marker ok.1 f
  have := marker ok.2 z
  have := travel_bound motion
  obtain ⟨_,_,_,_⟩ := Intro.grid u
  obtain ⟨_,_,_,_⟩ := Intro.grid v
  omega

theorem prices (h : Valid l) :
    (Visit 5 l.five 256 n → 1791 ≤ n) ∧
    (Visit 6 l.six 256 n → 1881 ≤ n) ∧
    (Visit 7 l.seven 256 n → 2662 ≤ n) := by
  refine ⟨fun v => ?_,fun v => ?_,fun v => ?_⟩
  · have := lower h.1 v
    omega
  · have := lower h.2.1 v
    omega
  · have := lower h.2.2 v
    omega

private theorem card : Intro.Visit 7 0 153 :=
  ⟨7,0,127,19,rfl,by decide,rfl,Intro.expires.mpr (by decide),rfl,by decide⟩

private theorem odd (n : Nat) : Parsed (32*n+32) (24+2*n+1) :=
  ⟨0,3,(Meter.batch (r := 0) (.scroll (d := 32) (batches n) (by decide))).tick.tick.tick.tick,
    .inr rfl⟩

theorem tight (h : Valid l) :
    Visit 5 l.five 256 1791 ∧ Visit 6 l.six 256 1881 ∧ Visit 7 l.seven 256 2662 := by
  have even : Parsed 2080 152 :=
    ⟨0,7,.batch (.scroll (d := 32) (batches 64) (by decide)),.inl rfl⟩
  refine ⟨⟨2080,1888,3712,1485,7,7,153,153,.inl ⟨152,?_,even⟩,.inl ⟨141,?_,odd 58⟩,
    by decide,cruise (by decide),card,card,by decide⟩,
    ⟨2304,1888,3936,1575,7,7,153,153,.inl ⟨167,?_,odd 71⟩,.inl ⟨141,?_,odd 58⟩,
    by decide,cruise (by decide),card,card,by decide⟩,
    ⟨3232,2912,5888,2356,7,7,153,153,.inl ⟨225,?_,odd 100⟩,.inl ⟨205,?_,odd 90⟩,
    by decide,cruise (by decide),card,card,by decide⟩⟩
  all_goals simp only [h.1.1.1,h.1.2.1,h.2.1.1.1,h.2.1.2.1,h.2.2.1.1,h.2.2.2.1,List.mem_singleton]

end Speedrun.Warps.LateWorlds
