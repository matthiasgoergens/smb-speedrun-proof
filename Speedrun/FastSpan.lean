import Speedrun.ResetLimits

namespace Speedrun.Warps.Skid
open Selector

/-- Between the selected resets allow variable gravity and the terminal
speed clamp. Only the suffix after the last visit below 469 needs a
bound on skipping a row or a landing observation. -/
structure FastPath (rom : ROM) (x y u : Nat → Int) (m j : Nat) : Prop where
  down : 0 ≤ u m
  quick : j = m+6 → 132 ≤ u m
  middle : 1280 ≤ y m % 4096
  last : 1280 ≤ y j % 4096
  low : 117*256 ≤ y m
  high : y j < 176*256
  step : ∀ t, m ≤ t → t < j →
    y (t+1) = y t + u t ∧ min 1024 (u t + 135) ≤ u (t+1)
  cap : ∀ t, m ≤ t → t < j → y t%4096 + u t < 5376 ∨
    ∃ r, m ≤ r ∧ r ≤ j ∧ y r%4096 < 1280
  landing : ∀ t, m < t → t < j → y t%4096 < 1280 →
    LandingTrace rom (x (t+1)) (y t) (u t)

theorem FastPath.blocked (floor : BandCode rom) (path : FastPath rom x y u m j)
    (room : m+6 ≤ j)
    (window : ∀ t, m < t → t < j → 469*256 ≤ x (t+1) ∧ x (t+1) < 483*256) :
    False := by
  have fall (t : Nat) (l : m ≤ t) (h : t ≤ j) : 0 ≤ u t ∧ (m < t → 0 < u t) := by
    induction l with
    | refl => exact ⟨path.down,by omega⟩
    | @step t l ih =>
      have := ih (by omega)
      have := (path.step t l h).2
      rw [Nat.succ_eq_add_one]
      omega
  have mono (a b : Nat) (l : m ≤ a) (p : a ≤ b) (h : b ≤ j) : y a ≤ y b := by
    induction p with
    | refl => omega
    | @step t p ih =>
      change a ≤ t at p
      have := ih (by omega)
      have := (fall t (by omega) (by omega)).1
      rw [Nat.succ_eq_add_one,(path.step t (by omega) h).1]
      omega
  have band (t : Nat) (lo : m ≤ t) (hi : t ≤ j) : 1280 ≤ y t%4096 := by
    by_cases first : t = m
    · rw [first]; exact path.middle
    by_cases last : t = j
    · rw [last]; exact path.last
    apply Int.le_of_not_gt
    intro gap
    obtain ⟨left,right⟩ := window t (by omega) (by omega)
    have := mono m t (by omega) lo hi
    have := mono t j (by omega) hi (by omega)
    have low := path.low
    have high := path.high
    have := (path.landing t (by omega) (by omega) gap).stop floor left right
      (by omega) (by omega) gap
    have := (fall t (by omega) hi).2 (by omega)
    omega
  have same (t : Nat) (lo : m ≤ t) (hi : t ≤ j) : y t < 4096*(y m/4096+1) := by
    induction lo with
    | refl => omega
    | @step t lo ih =>
      change m ≤ t at lo
      have prev := ih (by omega)
      rcases path.cap t lo hi with cap | ⟨r,l,h,window⟩
      · have move := (path.step t (by omega) hi).1
        have := band (t+1) (by omega) hi
        rw [Nat.succ_eq_add_one]
        omega
      exact (Int.not_lt.mpr (band r l h) window).elim
  have endRow := same j (by omega) (by omega)
  have := path.middle
  by_cases wide : m+7 ≤ j
  · have := bandSpan (y := y) m j wide (by decide : (96 : Int) ≤ 135) path.down
      (by omega) (fun t l h ↦ ⟨Int.le_of_eq (path.step t l h).1.symm,(path.step t l h).2⟩)
    omega
  have fast := path.quick (by omega)
  have a := path.step m (by omega) (by omega)
  have b := path.step (m+1) (by omega) (by omega)
  have c := path.step (m+2) (by omega) (by omega)
  have d := path.step (m+3) (by omega) (by omega)
  have e := path.step (m+4) (by omega) (by omega)
  have f := path.step (m+5) (by omega) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b c d e f
  have := mono (m+6) j (by omega) room (by omega)
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.FastPath.blocked
