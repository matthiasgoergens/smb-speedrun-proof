import Speedrun.Skid

namespace Speedrun.Warps.FreezeSearch
open Offsets

/-- Track elapsed time, lead and the number of separate contacts.
There is no restriction on how long each contact lasts, and no
slow recovery requirement for a prolonged drift. -/
inductive SeriesWith (x : Nat → Int) (drift : Nat → Nat → Prop) : Nat → Int → Nat → Prop where
  | start : SeriesWith x drift 50 112 0
  | run (prev : SeriesWith x drift a u c) (later : a ≤ b) (scroll : w ≤ max 112 u) :
      SeriesWith x drift b w c
  | bump (prev : SeriesWith x drift a u c)
      (hit : x (a+1) - x a ≤ 384)
      (pushes : drift a b)
      (duration : a+2 ≤ b)
      (camera : w ≤ u - 1 + x (b+15)/256 - x (a+1)/256)
      (trace : Recovery.Trace x b 21 v f) : SeriesWith x drift (b+21) w (c+1)

def Average (x : Nat → Int) (a b : Nat) :=
  x b - x (a+1) ≤ 256*((b : Int)-a-1)

abbrev Series (x : Nat → Int) := SeriesWith x (Average x)

/-- If the next move also ends with speed byte zero, it cannot
advance during ordinary recovery and only fourteen moves remain. -/
theorem delayed (r : Recovery.Trace x b 21 v f) (slow : v 1 ≤ 255) :
    x (b+15) - x b ≤ 2912 := by
  have shifted : Recovery.Trace x (b+1) 14 (fun i ↦ v (1+i)) (fun i ↦ f (1+i)) := by
    refine ⟨slow,fun i hi ↦ r.step (1+i) (by omega),?_⟩
    intro i hi
    rw [Nat.add_assoc b 1 i]
    exact r.move (1+i) (by omega)
  have h := charge (recovery_window shifted (k := 14) (by decide) (by decide))
  rw [show deficit Recovery.limit 14 = 6048 by decide,show b+1+14 = b+15 by omega] at h
  have first : x (b+1) - x b ≤ max 0 (16*(v 1/256)) := r.move 0 (by decide)
  unfold lost at h
  omega

/-- A release capable of making the previous frame rule must fall
inside this time and displacement range. -/
def Target (x : Nat → Int) (a b : Nat) :=
  let k := b-a-1
  let gain := x b - x (a+1)
  x (a+1) - x a ≤ 384 ∧ gain ≤ 256*((b : Int)-a-1) ∧
  8 ≤ k ∧ k ≤ 17 ∧ 1808 < gain ∧ 640*(k : Int) ≤ gain + 6864 ∧
    21 ≤ x (b+15)/256 - x (a+1)/256 ∧
    lost x (b+21) ≤ lost x a + 14224 ∧
    ∃ v f, Recovery.Trace x b 21 v f ∧
      (v 1 ≤ 255 → 2464 ≤ x b - 256*(x (a+1)/256))

theorem locate (path : Series x t l c) (cap : ∀ i < t, x (i+1) ≤ x i + 640) :
    50 ≤ t ∧ lost x 50 + 7744*(c : Int) ≤ lost x t ∧ (c = 0 → l ≤ 112) ∧
    (132 ≤ l → lost x t ≤ lost x 50 + 14224 →
      c = 1 ∧ ∃ a b, 50 ≤ a ∧ b+21 ≤ t ∧ Target x a b ∧
        l ≤ 111 + x (b+15)/256 - x (a+1)/256) := by
  induction path with
  | start => omega
  | @run a u c b w prev later scroll ih =>
    obtain ⟨lo,cost,zero,prior⟩ := ih (fun i hi ↦ cap i (by omega))
    have := mono cap later (Nat.le_refl b)
    refine ⟨by omega,by omega,by omega,?_⟩
    intro lead budget
    obtain ⟨one,p,q,start,finish,target,leadBound⟩ := prior (by omega) (by omega)
    exact ⟨one,p,q,start,by omega,target,by omega⟩
  | @bump a u c b w v f prev hit pushes duration camera trace ih =>
    obtain ⟨lo,cost,zero,_⟩ := ih (fun i hi ↦ cap i (by omega))
    unfold Average at pushes
    have paid := (narrow trace hit pushes duration camera).1
    refine ⟨by omega,by omega,by omega,?_⟩
    intro lead budget
    have one : c = 0 := by omega
    have := zero one
    refine ⟨by omega,a,b,lo,by omega,?_,by omega⟩
    have := thaw trace
    have h := charge (recovery_window trace (k := 21) (by decide) (by decide))
    rw [show deficit Recovery.limit 21 = 7104 by decide] at h
    unfold lost at *
    refine ⟨hit,pushes,by omega,by omega,by omega,by omega,by omega,by unfold lost; omega,v,f,trace,?_⟩
    intro slow
    have := delayed trace slow
    omega

/-- The main-room assumptions shared with Main, replacing its
preselected offset certificates with a series of arbitrary lengths. -/
structure RoomWith (x : Nat → Int) (drift : Nat → Nat → Prop) (n count : Nat) : Prop where
  start : x 0 ≤ 40*256
  opening : Window x 0 50 drop
  cap : ∀ i < n, x (i+1) ≤ x i + 640
  room : 56 ≤ n
  series : ∃ lead, SeriesWith x drift (n-6) lead count ∧ x n/256 ≤ 1216 + max 112 lead
  brake : Window x (n-6) 6 stop
  pipe : 1348*256 ≤ x n

abbrev Room (x : Nat → Int) := RoomWith x (Average x)

/-- A release at least 83 pixels before entry leaves time for the
whole recovery before braking, even at 2.5 pixels per tick. -/
def Protected (x : Nat → Int) (b : Nat) :=
  x b ≤ 1265*256 ∧ ∃ v f, Skid.Run x b v f

theorem earlierCamera (room : Room x n count) (early : n ≤ 576) :
    count = 1 ∧ ∃ a b, 50 ≤ a ∧ b+21 ≤ n-6 ∧ Target x a b ∧ ¬ Protected x b ∧
      x n/256 ≤ 1327 + x (b+15)/256 - x (a+1)/256 := by
  have op := charge room.opening
  have br := charge room.brake
  have := room.room
  rw [show deficit drop 50 = 17632 by decide,Nat.zero_add] at op
  rw [show deficit stop 6 = 1936 by decide,show n-6+6 = n by omega] at br
  obtain ⟨lead,path,scroll⟩ := room.series
  have := room.start
  have := room.pipe
  have budget : lost x (n-6) ≤ lost x 50 + 14224 := by
    unfold lost at *
    omega
  obtain ⟨one,a,b,start,finish,target,camera⟩ :=
    (locate path (fun i hi ↦ room.cap i (by omega))).2.2.2 (by omega) budget
  refine ⟨one,a,b,start,finish,target,?_,by omega⟩
  rintro ⟨edge,v,f,run⟩
  obtain ⟨hit,pushes,_,_,_,_,rise,_⟩ := target
  have price := (run.price hit pushes rise).2
  have space : b+27 ≤ n-6 := by
    have tail := mono room.cap (a := b) (b := n) (by omega) (by omega)
    unfold lost at tail
    omega
  have := mono room.cap start (by omega)
  have := mono room.cap space (by omega)
  omega

theorem earlier (room : Room x n count) (early : n ≤ 576) :
    count = 1 ∧ ∃ a b, 50 ≤ a ∧ b+21 ≤ n-6 ∧ Target x a b ∧ ¬ Protected x b := by
  obtain ⟨one,a,b,start,finish,target,fail,_⟩ := earlierCamera room early
  exact ⟨one,a,b,start,finish,target,fail⟩

end Speedrun.Warps.FreezeSearch
#print axioms Speedrun.Warps.FreezeSearch.earlier
