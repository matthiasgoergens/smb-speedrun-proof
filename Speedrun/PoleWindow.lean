import Speedrun.Return

namespace Speedrun.World11.Castle.Window

/-- Small Mario at the near side of the pole. The upper side probe
skips climbable tiles. The lower one adds (13,24). For X in the
grab window, the right foot (+12,+32) is over the base, and the
head (+8,+18) can cancel ascent before the foot test. -/
def contact (x y : Int) (rising : Bool) : Option Int :=
  if 3158 ≤ x ∧ x < 3162 ∧ 8 ≤ y ∧ y < 168 then
    if y < 160 then some y
    else if rising ∧ ¬ (3160 ≤ x ∧ 4 ≤ y % 16) then some y
    else if y % 16 < 5 then some 160 else none
  else none

theorem immediate (hit : contact x y rising = some height) (low : 162 ≤ height) :
    rising = true ∧ height = y ∧ 162 ≤ y ∧ y ≤ 167 ∧
    3158 ≤ x ∧ x ≤ 3161 ∧ (164 ≤ y → x < 3160) := by
  unfold contact at hit
  split at hit
  · split at hit
    · simp at hit; omega
    split at hit
    · rename_i asc
      simp at hit
      exact ⟨asc.1, by omega⟩
    · split at hit <;> simp at hit <;> omega
  · contradiction

/-- Ordinary gravity during an uninterrupted ascent. Allow any
nonnegative acceleration up to the table maximum each tick after
the first, even alternating between held and released gravity. -/
structure Rise (absolute n : Nat) (y v : Nat → Int) : Prop where
  start : y 0 = 176*256
  launch : v 0 = if 25 ≤ absolute then -1280 else -1024
  first : v 1 ≤ v 0 + (if 25 ≤ absolute then 40 else 32)
  move : ∀ i < n, y (i+1) = y i + v i
  gravity : ∀ i < n, v i ≤ v (i+1) ∧
    v (i+1) ≤ v i + (if 25 ≤ absolute then 144 else 112)

theorem rising_height (run : Rise a n y v) (neg : v n < 0)
    (le : k ≤ n) : y n ≤ y k ∧ v k ≤ v n := by
  induction n with
  | zero =>
    obtain rfl : k = 0 := by omega
    simp
  | succ n ih =>
    by_cases eq : k = n+1
    · subst k; simp
    have speed := run.gravity n (by omega)
    have move := run.move n (by omega)
    have prev := ih ⟨run.start, run.launch, run.first,
      fun i h => run.move i (by omega), fun i h => run.gravity i (by omega)⟩
      (by omega) (by omega)
    omega

theorem window (run : Rise a n y v) (neg : v n < 0)
    (lo : 162 ≤ y n / 256) (hi : y n / 256 ≤ 167) :
    (25 ≤ a ∧ n = 2 ∧ y n / 256 = 166) ∨
    (a < 25 ∧ n = 3 ∧ y n / 256 = 164) := by
  obtain ⟨start,launch,first,move,g⟩ := run
  have positive : 0 < n := by
    by_cases e : n = 0
    · subst n; omega
    · omega
  have m₁ := move 0 positive
  have g₁ := g 0 positive
  simp at m₁ g₁
  have two : 2 ≤ n := by
    by_cases e : n = 1
    · subst n; split at launch <;> omega
    · omega
  have m₂ := move 1 two
  have g₂ := g 1 two
  simp at m₂ g₂
  have run : Rise a n y v := ⟨start,launch,first,move,g⟩
  by_cases e : n = 2
  · subst n; split at launch <;> split at first <;> omega
  have m₃ := move 2 (by omega)
  have g₃ := g 2 (by omega)
  simp at m₃ g₃
  have h₃ := rising_height run neg (show 3 ≤ n by omega)
  by_cases fast : 25 ≤ a
  · simp [fast] at launch first g₂
    omega
  simp [fast] at launch first g₂ g₃
  by_cases e : n = 3
  · subst n; omega
  have m₄ := move 3 (by omega)
  simp at m₄
  have h₄ := rising_height run neg (show 4 ≤ n by omega)
  omega

/-- An arbitrary length jump beside the base. The trajectory is
uninterrupted vertically through the last pre-collision sample.
Only require a base step while the lower side probe sees the base. -/
def JumpGrab (s : Fall) (h : History) (n : Nat) : Prop :=
  ∃ y v x height w, ∃ (path : Nat → Hop),
    Rise s.absolute n y v ∧
    contact x (y n / 256) (decide (v n < 0)) = some height ∧ 162 ≤ height ∧
    path 0 = s.toHop ∧
    (∀ i, i+1 < n → 168 ≤ y (i+1) / 256 → BaseStep (path i) (path (i+1))) ∧
    let before := path (n-1)
    w ≤ max 0 before.v + 456 ∧ w / 256 ≤ 40 ∧
    before.x + 16 * (w / 256) = (x - 3158)*256 + h.fraction.val ∧
    (before.v < 0 → w / 256 ≤ 0 → h.direction = 2) ∧
    (before.v < 0 → 0 < w / 256 → h.direction = 1 ∧ (h.absolute.val : Int) = w / 256)

theorem timed (jump : JumpGrab s h n) : TimedRise s h n := by
  obtain ⟨y,v,x,height,w,path,run,hit,low,init,base,speed,cap,pos,left,fresh⟩ := jump
  obtain ⟨neg,_,lo,hi,xlo,xhi,_⟩ := immediate hit low
  have grab : GrabStep (path (n-1)) h :=
    ⟨w,speed,cap,by omega,by omega,by omega,left,fresh⟩
  have times := window run (of_decide_eq_true neg) lo hi
  obtain ⟨start,launch,first,move,g⟩ := run
  have m₁ := move 0 (by omega)
  have g₁ := g 0 (by omega)
  simp at m₁ g₁
  have one := base 0 (by omega) (by simp; split at launch <;> omega)
  rw [init] at one
  rcases times with ⟨fast,rfl,_⟩ | ⟨slow,rfl,_⟩
  · exact .inl ⟨rfl,fast,path 1,one,grab⟩
  · have m₂ := move 1 (by decide)
    simp [Nat.not_le.mpr slow] at launch m₂
    have two := base 1 (by decide) (by simp; omega)
    exact .inr ⟨rfl,path 1,path 2,one,two,grab⟩

end Speedrun.World11.Castle.Window

#print axioms Speedrun.World11.Castle.Window.window
#print axioms Speedrun.World11.Castle.Window.timed
