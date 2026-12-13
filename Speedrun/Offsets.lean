import Speedrun.Turn
import Speedrun.Recovery

namespace Speedrun.Warps.Offsets

/-- A window of updates bounded by high bytes of packed speeds.
Index zero denotes the first movement in the window. -/
def Window (x : Nat → Int) (a k : Nat) (limit : Nat → Int) :=
  ∀ i < k, x (a+i+1) - x (a+i) ≤ min 640 (16*(limit i / 256))

def deficit (f : Nat → Int) : Nat → Int
  | 0 => 0
  | i+1 => deficit f i + (640 - min 640 (16*(f i / 256)))

def lost (x : Nat → Int) (t : Nat) := 640*(t : Int) - x t

theorem charge (h : Window x a k f) :
    lost x a + deficit f k ≤ lost x (a+k) := by
  induction k with
  | zero => simp [deficit]
  | succ k ih =>
    have := ih (fun i hi => h i (by omega))
    have := h k (by omega)
    rw [← Nat.add_assoc,deficit]
    unfold lost at *
    omega

/-- First move at 304, then 152 per falling tick. After landing
give away doubled running friction immediately. -/
def drop (i : Nat) : Int :=
  152 + 152*min ((i : Int)+1) 34 + 456*max 0 ((i : Int)-33)

def recover (i : Nat) : Int := 255 + 456*((i : Int)+1)

def stop (i : Nat) : Int := 4095 + 456*(5-(i : Int))

/-- Cumulative speed envelope after pushing through a block. -/
def release (i : Nat) : Int := 304 + 304*((i : Int)+1)

/-- Project the local speed constraints onto displacement, allowing
arbitrary negative corrections during recovery. -/
theorem recovery_window (r : Recovery.Trace x b n v f) (time : k ≤ n) (len : k ≤ 21) :
    Window x b k Recovery.limit := by
  intro i hi
  have := r.speed (i := i) (by omega)
  have := r.move i (by omega)
  unfold Recovery.limit at *
  omega

theorem thaw (r : Recovery.Trace x b 21 v f) :
    x (b+15) - x b ≤ 3312 := by
  have h := charge (recovery_window r (k := 15) (by decide) (by decide))
  rw [show deficit Recovery.limit 15 = 6288 by decide] at h
  unfold lost at h
  omega

/-- A single contact that needs a sharper recovery analysis.
Count the ticks after impact and before the release, and their
net displacement. The last inequality excludes slow drifts. -/
def Candidate (k : Nat) (dx : Int) :=
  8 ≤ k ∧ k ≤ 18 ∧ 1808 < dx ∧ 640*(k : Int) < dx + 7200

/-- Any contact gaining 20 pixels of lead without paying the full
movement charge has to be in the candidate region. -/
theorem narrow (r : Recovery.Trace x b 21 v f)
    (hit : x (a+1) - x a ≤ 384)
    (pushes : x b - x (a+1) ≤ 256*((b : Int)-a-1))
    (duration : a+2 ≤ b)
    (camera : after ≤ before - 1 + x (b+15)/256 - x (a+1)/256) :
    lost x a + 7744 ≤ lost x (b+21) ∧
    (before+20 ≤ after → lost x (b+21) < lost x a + 14560 →
      Candidate (b-a-1) (x b - x (a+1))) := by
  have g := thaw r
  have h := charge (recovery_window r (k := 21) (by decide) (by decide))
  rw [show deficit Recovery.limit 21 = 7104 by decide] at h
  unfold Candidate lost at *
  omega

/-- A rightward impact followed by k updates before the recovery starts.
The camera can stand still throughout the pushes and 15 further updates.
The lead variables are whole pixels, measured at the beginning of the
episode and at the end of the freeze. -/
structure EpisodeFor (fast : Nat) (x : Nat → Int) (a b t : Nat) (before after : Int) : Prop where
  hit : x (a+1) - x a ≤ 384
  pushes : x b - x (a+1) ≤ 256*((b : Int)-a-1)
  duration : a+2 ≤ b
  camera : after ≤ before - 1 + x (b+15)/256 - x (a+1)/256
  recovery : (b ≤ a+1+fast ∧ t = b+21 ∧ Window x b 21 recover) ∨
    (t = b+33 ∧ Window x b 33 release) ∨
    (t = b+21 ∧ ¬ Candidate (b-a-1) (x b - x (a+1)) ∧
      ∃ v f, Recovery.Trace x b 21 v f)

abbrev Episode := EpisodeFor 6

/-- Each episode either pays the entire bill or gains fewer than
20 whole pixels and pays at least half. -/
theorem Episode.cost (e : Episode x a b t u v) :
    lost x a + 14560 ≤ lost x t ∨
    (v < u+20 ∧ lost x a + 7328 ≤ lost x t) := by
  obtain ⟨hit,pushes,duration,camera,(⟨short,rfl,w⟩|⟨rfl,w⟩|⟨rfl,exclude,_,_,trace⟩)⟩ := e
  · have h := charge w
    have g := charge (show Window x b 15 recover from fun i hi ↦ w i (by omega))
    rw [show deficit recover 21 = 6688 by decide] at h
    rw [show deficit recover 15 = 6064 by decide] at g
    unfold lost at *
    omega
  · have h := charge w
    have g := charge (show Window x b 15 release from fun i hi ↦ w i (by omega))
    rw [show deficit release 33 = 10080 by decide] at h
    rw [show deficit release 15 = 7152 by decide] at g
    unfold lost at *
    omega
  · obtain ⟨base,necessary⟩ := narrow trace hit pushes duration camera
    by_cases full : lost x a + 14560 ≤ lost x (b+21)
    · exact .inl full
    have : ¬ u+20 ≤ v := fun h ↦ exclude (necessary h (by omega))
    omega

/-- Between episodes, ordinary scrolling can restore the lead to 112
but cannot increase it further. The index records an upper bound. -/
inductive LeadFor (fast : Nat) (x : Nat → Int) : Nat → Int → Prop where
  | start : LeadFor fast x 50 112
  | run (prev : LeadFor fast x a u) (later : a ≤ b) (scroll : v ≤ max 112 u) : LeadFor fast x b v
  | bump (prev : LeadFor fast x a u) (episode : EpisodeFor fast x a b t u v) : LeadFor fast x t v

abbrev Lead := LeadFor 6

theorem mono (cap : ∀ i < n, x (i+1) ≤ x i + 640) (h : a ≤ b) (hi : b ≤ n) :
    lost x a ≤ lost x b := by
  induction h with
  | refl => omega
  | @step j _ ih =>
    have := ih (by omega)
    have := cap j hi
    rw [Nat.succ_eq_add_one]
    unfold lost at *
    omega

theorem Lead.cost (l : Lead x t v) (cap : ∀ i < t, x (i+1) ≤ x i + 640) :
    lost x 50 ≤ lost x t ∧
    (112 < v → lost x 50 + 7328 ≤ lost x t) ∧
    (132 ≤ v → lost x 50 + 14560 ≤ lost x t) := by
  induction l with
  | start => omega
  | @run a u b v prev later scroll ih =>
    have := ih (fun i hi ↦ cap i (by omega))
    have := mono cap later (Nat.le_refl b)
    omega
  | @bump a u b t v prev episode ih =>
    have duration := episode.duration
    have time : a ≤ t := by
      rcases episode.recovery with ⟨_,h,_⟩ | ⟨h,_⟩ | ⟨h,_⟩ <;> omega
    have := ih (fun i hi ↦ cap i (by omega))
    have := Episode.cost episode
    omega

/-- Accept the original slowdown windows or account for the camera
lead over any number of episodes. At entry the camera origin is
assumed to be at most 1216 and braking can restore at most 112
pixels of lead if the previous lead was smaller. -/
inductive BuildFor (fast : Nat) (x : Nat → Int) (endTick : Nat) : Prop where
  | drift (a : Nat) (first : 50 ≤ a) (last : a+40 ≤ endTick)
      (slow : x (a+19) - x a ≤ 17*256)
      (reset : Window x (a+19) 21 recover)
  | twice (a b : Nat) (first : 50 ≤ a) (sep : a+23 ≤ b) (last : b+23 ≤ endTick)
      (hit : x (a+2) - x a ≤ 640) (hit' : x (b+2) - x b ≤ 640)
      (reset : Window x (a+2) 21 recover)
      (reset' : Window x (b+2) 21 recover)
  | camera (lead : Int) (path : LeadFor fast x endTick lead)
      (pipe : x (endTick+6)/256 ≤ 1216 + max 112 lead)

abbrev Build := BuildFor 6

structure MainFor (fast : Nat) (x : Nat → Int) (n : Nat) : Prop where
  start : x 0 ≤ 40*256
  opening : Window x 0 50 drop
  cap : ∀ i < n, x (i+1) ≤ x i + 640
  room : 56 ≤ n
  offset : BuildFor fast x (n-6)
  brake : Window x (n-6) 6 stop
  pipe : 1348*256 ≤ x n

abbrev Main := MainFor 6

theorem offset_cost (m : Main x n) : lost x 50 + 14496 ≤ lost x (n-6) := by
  have price : deficit recover 21 = 6688 := by decide
  cases m.offset with
  | camera lead path pipe =>
    have := m.room
    rw [show n-6+6 = n by omega] at pipe
    have := m.pipe
    have := (Lead.cost path (fun i hi ↦ m.cap i (by omega))).2.2 (by omega)
    omega
  | drift a first last slow reset =>
    have := mono m.cap first (by omega)
    have := mono m.cap last (by omega)
    have h := charge reset
    rw [price,show a+19+21 = a+40 by omega] at h
    unfold lost at *
    omega
  | twice a b first sep last hit hit' reset reset' =>
    have := mono m.cap first (by omega)
    have := mono m.cap sep (by omega)
    have := mono m.cap last (by omega)
    have h := charge reset
    have g := charge reset'
    rw [price,show a+2+21 = a+23 by omega] at h
    rw [price,show b+2+21 = b+23 by omega] at g
    unfold lost at *
    omega

theorem lower (m : Main x n) : 577 ≤ n := by
  have a := charge m.opening
  have b := offset_cost m
  have c := charge m.brake
  have := m.room
  rw [show deficit drop 50 = 17632 by decide, Nat.zero_add] at a
  rw [show deficit stop 6 = 1936 by decide, show n-6+6 = n by omega] at c
  have := m.start
  have := m.pipe
  unfold lost at *
  omega

end Speedrun.Warps.Offsets
#print axioms Speedrun.Warps.Offsets.narrow
#print axioms Speedrun.Warps.Offsets.Lead.cost
#print axioms Speedrun.Warps.Offsets.lower
