import Speedrun.FallingBand

namespace Speedrun.Warps.Skid

/-- The Boolean records whether the initial gravity is still available.
Allow arbitrary hold length and a speed clamp once falling. -/
inductive MediumFlight (origin : Int) : Bool → Int → Int → Prop
  | launch : MediumFlight origin true (256*origin) (-1024)
  | held : MediumFlight origin true y v → MediumFlight origin true (y+v) (v+30)
  | fall : MediumFlight origin holding y v →
      (w = v+96 ∨ 1024 ≤ w) → MediumFlight origin false (y+v) w

private def height (h m : Int) :=
  -1024*(h+m) + 15*h*(h-1) + 30*h*m + 48*m*(m-1)

private theorem exactPhase (flight : MediumFlight origin holding y v) (slow : v ≤ 114) :
    ∃ h m : Nat, (holding = true → m = 0) ∧ v = -1024 + 30*(h : Int) + 96*m ∧
      y = 256*origin + height h m := by
  induction flight with
  | launch => exact ⟨0,0,fun _ ↦ rfl,by decide,by simp [height]⟩
  | @held y v _ ih =>
    obtain ⟨h,m,zero,speed,pos⟩ := ih (by omega)
    specialize zero rfl
    subst m
    refine ⟨h+1,0,fun _ ↦ rfl,by omega,?_⟩
    have step : height (↑(h+1 : Nat)) 0 = height h 0 + v := by
      rw [speed]
      simp only [height, Int.natCast_add, Int.natCast_one, Int.natCast_zero]
      grind
    rw [pos,Int.natCast_zero,step,Int.add_assoc]
  | @fall holding y v w _ clamp ih =>
    have advance : w = v+96 := clamp.resolve_right (by omega)
    obtain ⟨h,m,_,speed,pos⟩ := ih (by omega)
    refine ⟨h,m+1,by simp,by rw [advance,speed]; grind,?_⟩
    have step : height h (↑(m+1 : Nat)) = height h m + v := by
      rw [speed]
      simp only [height, Int.natCast_add, Int.natCast_one]
      grind
    rw [pos,step,Int.add_assoc]

/-- With an integer launch height, only two phases can fit nine
advances. The launch pixel is measured relative to the row top. -/
theorem MediumFlight.ninth (flight : MediumFlight origin holding y v)
    (down : 0 ≤ v) (slow : v ≤ 15)
    (bottom : 4096*row + 1280 ≤ y) (top : y + 8*v < 4096*row + 1408) :
    (origin = 16*row + 74 ∧ v = 8 ∧ y = 4096*row + 1340) ∨
    (origin = 16*row + 75 ∧ v = 2 ∧ y = 4096*row + 1312) := by
  obtain ⟨h,m,_,speed,pos⟩ := exactPhase flight (by omega)
  have checked : ∀ i : Fin 35, ∀ j : Fin 11,
      let a : Int := i.val
      let b : Int := j.val
      let w := -1024 + 30*a + 96*b
      let z := height a b
      0 ≤ w → w ≤ 15 → z%256 + 8*w < 128 →
        (w = 8 ∧ z = -17604) ∨ (w = 2 ∧ z = -17888) := by decide +kernel
  have residue : height h m % 256 + 8*v < 128 := by omega
  have hit := checked ⟨h,by omega⟩ ⟨m,by omega⟩
  change 0 ≤ -1024 + 30*(h : Int) + 96*m → _ at hit
  simp only [← speed] at hit
  have := hit down slow residue
  omega

/-- All integer launches at Y ≤ 185 qualify in the four wall bands.
Aligned launches qualify at any height. -/
def SafeOrigin (row origin : Int) :=
  origin ≠ 16*row + 74 ∧ origin ≠ 16*row + 75

theorem safeOrigin (height : origin ≤ 185 ∧ 7 ≤ row ∨ origin % 16 = 0) :
    SafeOrigin row origin := by unfold SafeOrigin; omega

theorem MediumFlight.miss (flight : MediumFlight origin holding y v)
    (safe : SafeOrigin row origin) (down : 0 ≤ v) (slow : v ≤ 15) :
    y < 4096*row + 1280 ∨ 4096*row + 1408 ≤ y + 8*v := by
  by_cases low : y < 4096*row + 1280
  · exact .inl low
  right
  apply Int.le_of_not_gt
  intro high
  have := flight.ninth down slow (by omega : 4096*row + 1280 ≤ y) high
  unfold SafeOrigin at safe
  omega

/-- Possible launch rows, entry speeds and launch subpixels for eight
descending probes. The launch pixel is aligned, but its fraction is free. -/
def EightPhase (levels v frac : Int) :=
  (levels = 2 ∧ v = 62 ∧ frac ≤ 131) ∨
  (levels = 3 ∧ v = 80 ∧ frac ≤ 183) ∨
  (levels = 4 ∧ v = 32 ∧ frac ≤ 79) ∨
  (levels = 4 ∧ v = 62 ∧ frac ≤ 233) ∨
  (levels = 4 ∧ v = 92 ∧ 202 ≤ frac)

set_option maxHeartbeats 2000000 in
theorem MediumFlight.eight (flight : MediumFlight (16*floorRow) holding (y-frac) v)
    (lo : 0 ≤ frac) (hi : frac < 256) (down : 0 ≤ v) (slow : v ≤ 114)
    (bottom : 4096*row + 1280 ≤ y) (top : y + 7*v < 4096*row + 2080) :
    EightPhase (floorRow-row) v frac := by
  obtain ⟨h,m,_,speed,pos⟩ := exactPhase flight slow
  have checked : ∀ i : Fin 38, ∀ j : Fin 12,
      let a : Int := i.val
      let b : Int := j.val
      let w := -1024 + 30*a + 96*b
      let z := height a b
      0 ≤ w → w ≤ 114 → 1025 ≤ z%4096 → z%4096 + 7*w < 2080 →
        (w = 62 ∧ z = -6678) ∨ (w = 80 ∧ z = -10952) ∨
        (w = 32 ∧ z = -14608) ∨ (w = 62 ∧ z = -14972) ∨
        (w = 92 ∧ z = -15306) := by decide +kernel
  have residue : height h m % 4096 = y - frac - 4096*row := by omega
  have hit := checked ⟨h,by omega⟩ ⟨m,by omega⟩
  change 0 ≤ -1024 + 30*(h : Int) + 96*m → _ at hit
  simp only [← speed,residue] at hit
  rcases hit down slow (by omega) (by omega) with h | h | h | h | h
  · exact .inl ⟨by omega,h.1,by omega⟩
  · exact .inr (.inl ⟨by omega,h.1,by omega⟩)
  · exact .inr (.inr (.inl ⟨by omega,h.1,by omega⟩))
  · exact .inr (.inr (.inr (.inl ⟨by omega,h.1,by omega⟩)))
  · exact .inr (.inr (.inr (.inr ⟨by omega,h.1,by omega⟩)))

/-- Launch displacement from the probe row, in subpixels. A fractional
start can put phases into the band which an integer start misses. -/
def NinthPhase (z v : Int) :=
  (v = 14 ∧ 12760 ≤ z ∧ z ≤ 12775) ∨
  (v = 8 ∧ 14220 ≤ z ∧ z ≤ 14283) ∨
  (v = 2 ∧ 15494 ≤ z ∧ z ≤ 15605) ∨
  (v = 14 ∧ 18414 ≤ z ∧ z ≤ 18429) ∨
  (v = 8 ∧ 18884 ≤ z ∧ z ≤ 18947) ∨
  (v = 2 ∧ 19168 ≤ z ∧ z ≤ 19279)

theorem MediumFlight.ninthFraction (flight : MediumFlight origin holding (y-frac) v)
    (down : 0 ≤ v) (slow : v ≤ 15)
    (bottom : 4096*row + 1280 ≤ y) (top : y + 8*v < 4096*row + 1408) :
    NinthPhase (256*origin + frac - 4096*row) v := by
  obtain ⟨h,m,_,speed,pos⟩ := exactPhase flight (by omega)
  have checked : ∀ i : Fin 35, ∀ j : Fin 11,
      let a : Int := i.val
      let b : Int := j.val
      let w := -1024 + 30*a + 96*b
      let z := height a b
      0 ≤ w → w ≤ 15 →
        (w = 14 ∧ z = -11480) ∨ (w = 8 ∧ z = -12940) ∨
        (w = 2 ∧ z = -14214) ∨ (w = 14 ∧ z = -17134) ∨
        (w = 8 ∧ z = -17604) ∨ (w = 2 ∧ z = -17888) := by decide +kernel
  have hit := checked ⟨h,by omega⟩ ⟨m,by omega⟩
  change 0 ≤ -1024 + 30*(h : Int) + 96*m → _ at hit
  simp only [← speed] at hit
  unfold NinthPhase
  rcases hit down slow with h | h | h | h | h | h <;> omega

/-- Even a fractional start above an aligned floor misses all six windows. -/
theorem NinthPhase.unaligned (phase : NinthPhase (256*(16*floorRow) + frac - 4096*row) v)
    (lo : 0 ≤ frac) (hi : frac < 256) : False := by
  unfold NinthPhase at phase
  omega

private theorem MediumFlight.release (flight : MediumFlight origin holding y v) :
    MediumFlight origin false (y+v) (v+96) := .fall flight (.inl rfl)

/-- A fractional start at 49 + 216/256 pixels below the row origin
in screen Y fits the lower edge of the first window. -/
theorem ninthExample :
    MediumFlight 49 false (1280-216) 14 ∧ NinthPhase (256*49+216) 14 ∧
    1280 + 8*(14 : Int) < 1408 := by
  refine ⟨?_,by unfold NinthPhase; decide,by decide⟩
  have start : MediumFlight 49 true (256*49) (-1024) := .launch
  have held := start.held.held.held.held.held.held.held.held.held
  exact held.release.release.release.release.release.release.release.release

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.MediumFlight.ninthFraction
#print axioms Speedrun.Warps.Skid.ninthExample
#print axioms Speedrun.Warps.Skid.MediumFlight.eight
#print axioms Speedrun.Warps.Skid.MediumFlight.ninth
