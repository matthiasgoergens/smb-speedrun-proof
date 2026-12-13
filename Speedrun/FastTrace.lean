import Speedrun.FastSpan
import Speedrun.RapidWindow

namespace Speedrun.Warps.Skid
open Selector World11.Bonus

/-- Age is measured at the first selected reset. No probe data are
required between the first and middle resets. For the last reset
allow a direct offset check beyond the tested side columns. -/
def FastTrace (rom : ROM) (x : Nat → Int) (i m j : Nat) :=
  StripCode rom ∧ OffsetCode rom ∧
  ∃ (hold age : Nat) (pixel frac : Int), 1 ≤ hold ∧ hold ≤ 32 ∧
    pixel%8 ≠ 7 ∧ 0 ≤ frac ∧ frac < 256 ∧
    let s := fun t ↦ (launch hold).after (age+(t-i))
    let y := fun t ↦ 256*pixel + frac + (s t).y
    RapidStep rom (x i) (x (i+1)) (y i) (s i).v ∧
    RapidStep rom (x m) (x (m+1)) (y m) (s m).v ∧
    (OffsetPass rom (y j) ∨ (x (j+1) < 479*256 ∧
      RapidStep rom (x j) (x (j+1)) (y j) (s j).v)) ∧
    117*256 ≤ y m ∧ y j < 176*256 ∧
    ∀ t, m < t → t < j → y t%4096 < 1280 →
      LandingTrace rom (x (t+1)) (y t) (s t).v

theorem FastTrace.project (motion : MotionCode rom) (wall : ImpedeBlock rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (gate : FootGate rom)
    (trace : FastTrace rom x i m j) (room : m+4 ≤ j)
    (first : LargeReset x v i) (mid : LargeReset x v m) (last : LargeReset x v j)
    (left : 463*256 ≤ x (i+1)) (right : x (i+1) < 477*256)
    (inside : x (m+1) < 479*256) (after : ∀ t, m < t → t ≤ j+1 → 469*256 ≤ x t) :
    ∃ y u, FastPath rom x y u i m j := by
  obtain ⟨strip,offset,hold,age,pixel,frac,lo,hi,aligned,l,h,entry,middle,exit,
    low,high,land⟩ := trace
  let s := fun t ↦ (launch hold).after (age+(t-i))
  let y := fun t ↦ 256*pixel + frac + (s t).y
  obtain ⟨_,down,band⟩ := entry.foot motion wall loop column strip gate offset
    (by have := first.2; omega) left (by omega)
  have deep := (middle.foot motion wall loop column strip gate offset
    (by have := mid.2; omega) (by have := after (m+1) (by omega) (by omega); omega) inside).2.2
  have endBand : 1280 ≤ y j%4096 := by
    rcases exit with seen | ⟨bound,seen⟩
    · exact seen.band offset
    exact (seen.foot motion wall loop column strip gate offset
      (by have := last.2; omega)
      (by have := after (j+1) (by omega) (by omega); omega) bound).2.2
  have next (t : Nat) (a : i ≤ t) : s (t+1) = (s t).step := by
    unfold s
    rw [show age+(t+1-i)=age+(t-i)+1 by omega,Flight.after_add]
    rfl
  have fall (t : Nat) (a : i ≤ t) : 0 ≤ (s t).v ∧ (s t).hold = 0 := by
    have exp : (s t).hold = 0 ∨ (s t).v + 40*((s t).hold : Int) ≤ 0 := fastExpired hi _
    suffices 0 ≤ (s t).v by omega
    clear exp
    induction a with
    | refl => exact down
    | @step t a ih =>
      rw [Nat.succ_eq_add_one,next t a]
      simp only [Flight.step]
      repeat' split <;> omega
  refine ⟨y,fun t ↦ (s t).v,down,band,deep,endBand,low,high,?_,?_,land⟩
  · intro t a _
    unfold y
    rw [next t a]
    simp only [Flight.step,(fall t a).2,↓reduceIte,Int.add_assoc,true_and]
    split <;> omega
  · intro t _ _
    exact fastNoSkip lo hi (age+(t-i)) pixel frac aligned l h

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.FastTrace.project
