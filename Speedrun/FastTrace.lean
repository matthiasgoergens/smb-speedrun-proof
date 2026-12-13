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
    0 ≤ frac ∧ frac < 256 ∧
    let s := fun t ↦ (launch hold).after (age+(t-i))
    let y := fun t ↦ 256*pixel + frac + (s t).y
    (j = m+6 → RapidChoice rom (x i) (x (i+1)) (FootPass rom (s i).v)) ∧
    RapidStep rom (x m) (x (m+1)) (y m) (s m).v ∧
    (OffsetPass rom (y j) ∨ (x (j+1) < 479*256 ∧
      RapidStep rom (x j) (x (j+1)) (y j) (s j).v)) ∧
    117*256 ≤ y m ∧ y j < 176*256 ∧
    ∀ t, m < t → t < j → y t%4096 < 1280 →
      LandingTrace rom (x (t+1)) (y t) (s t).v

def nextSpeedY (v : Int) :=
  let w := v+144
  if 1024 ≤ w ∧ 128 ≤ w%256 then 1024 else w

/-- If a six-pixel move skips one landing window, a neighbouring
window must lie inside any seven-probe interval containing the step. -/
theorem skipNeighbour {y u : Nat → Int} (room : m+6 ≤ j)
    (move : ∀ r, m ≤ r → r < j → y (r+1) = y r + u r ∧ u (r+1) = nextSpeedY (u r))
    (lo : m ≤ t) (hi : t < j) (speed : u t = 1288) (skip : 5376 ≤ y t%4096 + u t) :
    ∃ r, m ≤ r ∧ r ≤ j ∧ y r%4096 < 1280 := by
  by_cases late : m+3 ≤ t
  · obtain ⟨r,e⟩ : ∃ r, t = r+3 := ⟨t-3,by omega⟩
    subst t
    have prev (v : Int) (nz : nextSpeedY v ≠ 1024) : nextSpeedY v = v+144 := by
      simp only [nextSpeedY] at nz ⊢
      split
      · rename_i h
        rw [ite_eq_left h] at nz
        exact (nz rfl).elim
      · rfl
    obtain ⟨a,va⟩ := move r (by omega) (by omega)
    obtain ⟨b,vb⟩ := move (r+1) (by omega) (by omega)
    obtain ⟨c,vc⟩ := move (r+2) (by omega) (by omega)
    simp only [Nat.add_assoc,Nat.reduceAdd] at b vb c vc
    rw [prev _ (by omega : nextSpeedY (u (r+2)) ≠ 1024)] at vc
    rw [prev _ (by omega : nextSpeedY (u (r+1)) ≠ 1024)] at vb
    rw [prev _ (by omega : nextSpeedY (u r) ≠ 1024)] at va
    exact ⟨r,by omega,by omega,by omega⟩
  obtain ⟨a,va⟩ := move t lo hi
  obtain ⟨b,vb⟩ := move (t+1) (by omega) (by omega)
  obtain ⟨c,vc⟩ := move (t+2) (by omega) (by omega)
  obtain ⟨d,_⟩ := move (t+3) (by omega) (by omega)
  simp only [Nat.add_assoc,Nat.reduceAdd] at b vb c vc d
  rw [speed,show nextSpeedY 1288 = 1024 by decide] at va
  rw [va,show nextSpeedY 1024 = 1024 by decide] at vb
  rw [vb,show nextSpeedY 1024 = 1024 by decide] at vc
  exact ⟨t+4,by omega,by omega,by omega⟩

theorem FastTrace.project (motion : MotionCode rom) (wall : ImpedeBlock rom)
    (loop : Side.Code rom) (column : ColumnCode rom) (gate : FootGate rom)
    (trace : FastTrace rom x i m j) (order : i ≤ m) (wide : i+7 ≤ j) (room : m+6 ≤ j)
    (first : LargeReset x v i) (mid : LargeReset x v m) (last : LargeReset x v j)
    (left : 463*256 ≤ x (i+1)) (right : x (i+1) < 477*256)
    (inside : x (m+1) < 479*256) (after : ∀ t, m < t → t ≤ j+1 → 469*256 ≤ x t) :
    ∃ y u, FastPath rom x y u m j := by
  obtain ⟨strip,offset,hold,age,pixel,frac,lo,hi,l,h,entry,middle,exit,
    low,high,land⟩ := trace
  let s := fun t ↦ (launch hold).after (age+(t-i))
  let y := fun t ↦ 256*pixel + frac + (s t).y
  obtain ⟨_,down,deep⟩ := middle.foot motion wall loop column strip gate offset
    (by have := mid.2; omega) (by have := after (m+1) (by omega) (by omega); omega) inside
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
  have fall (p : Nat) (base : i ≤ p) (sign : 0 ≤ (s p).v) (t : Nat) (a : p ≤ t) : 0 ≤ (s t).v ∧ (s t).hold = 0 := by
    have exp : (s t).hold = 0 ∨ (s t).v + 40*((s t).hold : Int) ≤ 0 := fastExpired hi _
    suffices 0 ≤ (s t).v by omega
    clear exp
    induction a with
    | refl => exact sign
    | @step t a ih =>
      change p ≤ t at a
      rw [Nat.succ_eq_add_one,next t (by omega)]
      simp only [Flight.step]
      repeat' split <;> omega
  have quick (short : j = m+6) : 132 ≤ (s m).v := by
    have early := ((entry short).required motion wall loop column strip
      (by have := first.2; omega) left (by omega)).down gate
    have prev := fall i (by omega) early (m-1) (by omega)
    rw [show s m = (s (m-1)).step by
      simpa only [show m-1+1=m by omega] using next (m-1) (by omega)]
    simp only [Flight.step,prev.2,↓reduceIte]
    split <;> omega
  refine ⟨y,fun t ↦ (s t).v,down,quick,deep,endBand,low,high,?_,?_,land⟩
  · intro t a _
    unfold y
    rw [next t (by omega)]
    simp only [Flight.step,(fall m order down t a).2,↓reduceIte,Int.add_assoc,true_and]
    split <;> omega
  · intro t a z
    by_cases safe : y t%4096 + (s t).v < 5376
    · exact .inl safe
    right
    have peak : (s t).v ≤ 1280 ∨ ((s t).v = 1288 ∧
        ((s t).y%2048 = 240 ∨ (s t).y%2048 = 80)) := fastPeak lo hi _
    apply skipNeighbour (u := fun t ↦ (s t).v) room _ a z (by omega) (by omega)
    intro r le _
    have later : i ≤ r := by omega
    unfold y
    rw [next r later]
    simp only [Flight.step,(fall m order down r le).2,↓reduceIte,Int.add_assoc,nextSpeedY,and_self]

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.skipNeighbour
#print axioms Speedrun.Warps.Skid.FastTrace.project
