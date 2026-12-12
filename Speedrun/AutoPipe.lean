import Speedrun.PipeIntro
import Speedrun.Friction

namespace Speedrun.Warps.Intro.Auto
open NES

/-- The entrance runs on flat land. The direction and velocity
survive across frames, including the first side-pipe collision. -/
structure Walk where
  x : PlayerX
  v : Velocity
  moving : Bool
  inside : Bool
  timer : Nat

def start : Walk := ⟨⟨0,40,0⟩,⟨0,0⟩,false,false,0⟩

def Walk.right (s : Walk) : Bool := !s.inside || s.x.pixel.val % 16 != 0

def Walk.base (s : Walk) : Velocity :=
  if s.inside then ⟨if s.right then 8 else 0,s.v.force⟩ else s.v

def Walk.buttons (s : Walk) : Fin 4 := if s.right then 1 else 0

def Walk.speed (s : Walk) :=
  s.base.friction (physics false .walk false true (!s.moving)) s.buttons

/-- A right probe at X+13 touches the pipe at column ten. Assume
the pipe remains solid through alignment and the camera is on page
zero. Reload after the movement, then DEC only if already inside. -/
def Walk.finish (s : Walk) (x : PlayerX) (v : Velocity) : Walk :=
  let contact := (x.pixel.val+13)/16 == 10
  let reload := contact && x.pixel.val % 16 != 0
  let timer := if reload then 160 else s.timer
  ⟨x,v,s.moving || v.speed.val != 0,s.inside || contact,
    if s.inside then World11.Transfer.remaining timer else timer⟩

def Walk.step (s : Walk) :=
  s.finish (s.x.move s.speed.speed).1 s.speed

def Walk.done (s : Walk) := s.inside && s.timer == 0

def walk (s : Walk) : Nat → Walk
  | 0 => s
  | n+1 => walk s.step n

/-- Count calls up to the first transition to the next area. -/
def first (s : Walk) : Nat → Bool
  | 0 => s.done
  | n+1 => !s.done && first s.step n

theorem first_iff (s : Walk) (n : Nat) : first s n = true ↔
    (walk s n).done = true ∧ ∀ i < n, (walk s i).done = false := by
  induction n generalizing s with
  | zero => simp [first,walk]
  | succ n ih =>
    simp only [first,Bool.and_eq_true,Bool.not_eq_true',ih,walk]
    constructor
    · rintro ⟨no,yes,prev⟩
      refine ⟨yes,?_⟩
      rintro (_|i) h
      · exact no
      exact prev i (by omega)
    · rintro ⟨yes,prev⟩
      exact ⟨prev 0 (by omega),yes,fun i h => prev (i+1) (by omega)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem duration : first start 334 = true := by decide +kernel

theorem walk_time (done : (walk start n).done = true) : 334 ≤ n := by
  have h := ((first_iff _ _).mp duration).2
  exact Nat.le_of_not_gt (fun lt => by have := h n lt; simp [done] at this)

/-- Only the short downward flight is needed. The first entrance
update changes the grounded state to falling without integrating. -/
structure Drop where
  y : Nat
  v : Nat
  deriving DecidableEq

def origin : Drop := ⟨32*256,0⟩

def Drop.step (d : Drop) : Drop :=
  let w := d.v+40
  ⟨d.y+d.v,if 1024 ≤ w ∧ 128 ≤ w%256 then 1024 else w⟩

def gravity : Nat → Drop
  | 0 => origin
  | n+1 => (gravity n).step

def descent (n : Nat) := gravity (n-1)

theorem drop_time (land : 48*256 ≤ (descent n).y) : 16 ≤ n := by
  have short : ∀ i : Fin 16, (descent i.val).y < 48*256 := by decide +kernel
  exact Nat.le_of_not_gt (fun h => Nat.not_lt_of_le land (short ⟨n,h⟩))

/-- The same screen tasks as in Pipe.Path. Here the walk carries
velocity and position bytes and the switch to the next room is
triggered by the area countdown. Allow extra time between calls. -/
def Path (elapsed : Nat) :=
  ∃ entry n setup render drop,
    Visit 19 0 (entry+1) ∧ (walk start n).done = true ∧
    Pipe.Skip setup ∧ Control (render+1) ∧ 48*256 ≤ (descent drop).y ∧
    entry + n + setup + render + drop + 1 + 2 ≤ elapsed

theorem lower (h : Path elapsed) : 542 ≤ elapsed := by
  obtain ⟨_,_,_,_,_,v,done,s,c,y,time⟩ := h
  obtain ⟨_,phase,lo,hi⟩ := grid v
  have := walk_time done
  have := Pipe.skip_time s
  have := control_time c
  have := drop_time y
  omega

theorem reference : Path 542 :=
  ⟨164,334,7,18,16,
    ⟨7,12,139,19,rfl,by decide,by decide,expires.mpr (by decide),rfl,by decide⟩,
    ((first_iff _ _).mp duration).1,rfl,rfl,by decide,by decide⟩

end Speedrun.Warps.Intro.Auto
#print axioms Speedrun.Warps.Intro.Auto.duration
#print axioms Speedrun.Warps.Intro.Auto.lower
#print axioms Speedrun.Warps.Intro.Auto.reference
