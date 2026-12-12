import Speedrun.FlagStages
import Speedrun.PoleWindow

namespace Speedrun.Warps.Rebound

/-- Signed subpixels, increasing downwards. The last bounce may have
any initial speed. Use the smallest NTSC jump gravity throughout. -/
structure Air where
  y : Int
  v : Int

def Step (a b : Air) :=
  b.y ≤ a.y + a.v ∧ min 1024 (a.v + 30) ≤ b.v

def rise : Nat → Int
  | 0 => 0
  | k+1 => rise k + 30 * ((k : Int) + 1)

theorem height (run : Runs Step k a b) (up : b.v < 0) :
    a.y ≥ b.y - (k : Int) * b.v + rise k := by
  induction run with
  | zero => simp [rise]
  | @tick n s t u _ step ih =>
    unfold Step at step
    have prev := ih (by omega)
    have le := Int.mul_le_mul_of_nonneg_left (show t.v ≤ u.v - 30 by omega)
      (Int.natCast_nonneg n)
    rw [rise,Int.natCast_succ,Int.add_mul,Int.one_mul]
    rw [Int.mul_sub] at le
    omega

theorem short (run : Runs Step k a b) (start : a.y < 185*256)
    (deep : 162*256 ≤ b.y) (up : b.v < 0) : k ≤ 19 := by
  have h := height run up
  have neg := Int.mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg k)
    (show b.v ≤ 0 by omega)
  by_cases long : 20 ≤ k
  · have monotone : rise 20 ≤ rise k := by
      clear h run neg
      induction long with
      | refl => exact Int.le_refl _
      | step _ ih =>
        conv => rhs; rw [rise]
        omega
    have : rise 20 = 6300 := by decide
    omega
  · omega

/-- Enemy X at the final stomp, in integer pixels. Count the first
move already on the activation tick. Earlier origins and launches
in any slot are allowed, regardless of the random number generator. -/
inductive Source (stamp x : Nat) : Prop where
  | bill (origin s : Nat) :
      origin ≤ 3056 → s ≤ stamp → Surface (origin + 40) s →
      x*256 ≤ origin*256 + 255 + 384*(stamp+1-s) → Source stamp x
  | walker (origin s : Nat) :
      origin ≤ 3248 → s ≤ stamp → Surface (origin - 256) s →
      x*256 ≤ origin*256 + 255 + 128*(stamp+1-s) → Source stamp x
  | behind : x ≤ 3385 → Source stamp x

/-- The reference enemy box extends to X+13 and Mario's starts at
X+3. Give the player two more pixels. Translate the ordinary near-side
pole test from 1-1 to 8-2 by adding 288 pixels to the probe X. -/
def Bounce (grab : Nat) :=
  ∃ stamp k x, ∃ (a b : Air) (mario : Nat) (probe contactY : Int),
    stamp + k = grab ∧ Source stamp x ∧
    Runs Step k a b ∧ a.y < 185*256 ∧
    World11.Castle.Window.contact probe (b.y / 256) (decide (b.v < 0)) = some contactY ∧
    162 ≤ contactY ∧ mario ≤ (x+12)*256 + 255 ∧
    (probe + 288)*256 ≤ (mario : Int) + 640*k

theorem late (run : Bounce grab) : 1478 ≤ grab := by
  obtain ⟨stamp,k,x,a,b,mario,probe,contactY,eq,src,flight,start,hit,low,overlap,reach⟩ := run
  obtain ⟨up,_,deep,_,left,_⟩ := World11.Castle.Window.immediate hit low
  have duration := short flight start (by omega) (of_decide_eq_true up)
  cases src with
  | behind => omega
  | bill origin s last activated path move =>
    by_cases far : 916 ≤ origin+40
    · have bound := surface_bound path far
      have : 2*origin ≤ 3*s + 2393 := by by_cases e : s = 1239 <;> omega
      omega
    · omega
  | walker origin s last activated path move =>
    by_cases far : 916 ≤ origin-256
    · have bound := surface_bound path far
      omega
    · omega

end Speedrun.Warps.Rebound
#print axioms Speedrun.Warps.Rebound.late
