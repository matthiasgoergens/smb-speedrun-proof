import Speedrun.Draw
import Speedrun.LastInput

namespace Speedrun.Warps.FirstHop
open Coast LastInput

/-- Spawn at X = 4720. The first range draw happens four
updates later. Use relative X while walking around that origin. -/
def extent (draw : Nat) : Int :=
  match draw % 4 with
  | 0 => 33
  | 1 => 65
  | 2 => 17
  | _ => 49

def walk (range : Int) : Nat → Int × Int
  | 0 => (0,2)
  | k+1 =>
    let (x,v) := walk range k
    let z := x+v
    (z,if range ≤ z then -1 else if z ≤ -range then 1 else v)

/-- At timer 1 the enemy rises one pixel and launches with
velocity -2. The fractional Y accumulator is inherited. -/
def hop (frac : Int) : Nat → Int × Int
  | 0 => (127*256+frac,-512)
  | k+1 =>
    let (y,v) := hop frac k
    let w := v+15
    (y+v,if 512 ≤ w ∧ 128 ≤ w % 256 then 512 else w)

def enemyX (draw elapsed : Nat) := 4720 + (walk (extent draw) (elapsed/4)).1
def enemyY (frac : Int) (elapsed : Nat) :=
  if elapsed < 31 then 128 else (hop frac (elapsed-31)).1/256

theorem hop_offset (frac : Int) (i : Nat) :
    (hop frac i).1 = (hop 0 i).1 + frac ∧ (hop frac i).2 = (hop 0 i).2 := by
  induction i with
  | zero => simp [hop]
  | succ i ih =>
    simp only [hop,ih.1,ih.2]
    exact ⟨by omega,trivial⟩

/-- Screen left 17*256+65 with lead 112. At the first crossing,
all earlier steps are below threshold. -/
def Spawn (tick : Nat) :=
  32 ≤ tick ∧ tick ≤ 244 ∧
  ∃ x : Nat → Int, (∀ i, 32 ≤ i → i ≤ 244 → CastleRuns.Run i (x i - 4152*256)) ∧
    (∀ i, 32 ≤ i → i ≤ 244 → 4804*256 ≤ x i + 640*(278-(i : Int))) ∧
    (∀ i, 32 ≤ i → i < tick → x i < 4529*256) ∧ 4529*256 ≤ x tick

theorem spawn_time (h : Spawn t) : t = 168 := by
  obtain ⟨lo,hi,x,reach,deadline,before,cross⟩ := h
  have := CastleRuns.run_bound (reach t lo hi)
  have := deadline 168 (by decide) (by decide)
  by_cases late : 168 < t
  · have := before 168 (by decide) late
    omega
  omega

theorem spawn_ref : Spawn 168 := by
  refine ⟨by decide,by decide,fun i => 4152*256 + 640*(i : Int)-10736,?_,?_,?_,by decide⟩
  · intro i lo hi
    dsimp
    exact CastleRuns.run_ok lo (by omega) (by omega)
  · intro i lo hi
    dsimp
    omega
  · intro i lo hi
    dsimp
    omega

/-- Assume the first hop proceeds uninterrupted, using slot 1
and the supplied walking range. Check survival on room tick 244 + i. -/
def SceneFor (rule : Nat → Int → Prop) (i : Nat) (survives : Int → Int → Int → Int → Prop) (axe : Nat) (a : Arc) (h n : Nat) :=
  axe = 17865 → 34 ≤ n →
    ∃ tick width frac d, Spawn tick ∧ rule tick width ∧
      0 ≤ frac ∧ frac < 256 ∧ CastleRuns.Run (244+i) d ∧
      4804*256 ≤ 4152*256+d+((34-i : Nat) : Int)*640 ∧
      survives (4152+d/256) ((atTick a h (n-(34-i))).y/256)
        (4720 + (walk width ((244+i-tick)/4)).1) (enemyY frac (244+i-tick))

abbrev SceneAt := SceneFor (fun tick width => width = extent (Draw.draw (17587+tick+4)))
abbrev SceneWith := SceneAt 0
abbrev Scene := SceneWith Clear

theorem predictedFor {rule : Nat → Int → Prop} (force : ∀ width, rule 168 width → width = 17)
    (choice : i = 0 ∨ i = 1) (scene : SceneFor rule i survives axe a h n) (early : axe = 17865)
    (long : 34 ≤ n) :
    ∃ d y : Int, CastleRuns.Run (244+i) d ∧ 4804*256 ≤ 4152*256+d+((34-i : Nat) : Int)*640 ∧
      95 ≤ y ∧ y ≤ 96 ∧ survives (4152+d/256) ((atTick a h (n-(34-i))).y/256) 4728 y := by
  obtain ⟨tick,width,frac,d,spawn,range,lo,hi,run,pace,clear⟩ := scene early long
  have eq := spawn_time spawn
  subst tick
  have x : 4720 + (walk width ((244+i-168)/4)).1 = 4728 := by
    rw [force width range]
    rcases choice with rfl|rfl <;> decide
  have y : 95 ≤ enemyY frac (244+i-168) ∧ enemyY frac (244+i-168) ≤ 96 := by
    rcases choice with rfl|rfl
    · change 95 ≤ (hop frac 45).1/256 ∧ (hop frac 45).1/256 ≤ 96
      rw [(hop_offset frac 45).1,show (hop 0 45).1 = 24322 by decide +kernel]
      omega
    change 95 ≤ (hop frac 46).1/256 ∧ (hop frac 46).1/256 ≤ 96
    rw [(hop_offset frac 46).1,show (hop 0 46).1 = 24485 by decide +kernel]
    omega
  rw [x] at clear
  exact ⟨d,_,run,pace,y.1,y.2,clear⟩

theorem predictedAt (choice : i = 0 ∨ i = 1) (scene : SceneAt i survives axe a h n) (early : axe = 17865)
    (long : 34 ≤ n) :
    ∃ d y : Int, CastleRuns.Run (244+i) d ∧ 4804*256 ≤ 4152*256+d+((34-i : Nat) : Int)*640 ∧
      95 ≤ y ∧ y ≤ 96 ∧ survives (4152+d/256) ((atTick a h (n-(34-i))).y/256) 4728 y := by
  refine predictedFor ?_ choice scene early long
  intro width eq
  rw [eq, show 17587+168+4 = 17759 by decide, Draw.first]
  rfl

theorem guard (scene : Scene axe a h n) : Guard axe a h n := by
  intro early long
  obtain ⟨d,y,run,pace,top,bottom,clear⟩ := predictedAt (.inl rfl) scene early long
  exact ⟨d,4728,y,run,pace,by decide,by decide,by omega,by omega,clear⟩

def Model (ws : List Nat) (last axe : Nat) :=
  AnyPercent.Model ws axe ∧ last ≤ axe ∧
    ∃ a h n, Jump last axe a h n ∧ Scene axe a h n

theorem optimal : Model target 17844 17866 ∧
    ∀ ws last axe, Model ws last axe → 17844 ≤ last := by
  constructor
  · exact ⟨delayed_axe,by decide,.run,22,44,
      ⟨by decide,by decide,by decide,by decide⟩,
      fun h => False.elim ((by decide : 17866 ≠ 17865) h)⟩
  · rintro ws last axe ⟨route,order,a,h,n,jump,scene⟩
    exact LastInput.minimum (ws := ws) (axe := axe)
      ⟨route,order,a,h,n,jump,guard scene⟩

end Speedrun.Warps.FirstHop
#print axioms Speedrun.Warps.FirstHop.optimal
