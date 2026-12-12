import Speedrun.NormalRoute
import Speedrun.FlagWitness
import Speedrun.WarpRoute

namespace Speedrun.Warps
open World11

/-- Time to a first-control boundary at phase 1. The enabled
clock advances from the previous phase. Omit optional stalls from
both the charged segment and this clock. Count only mandatory loads. -/
def Card (phase lag before elapsed : Nat) :=
  ∃ enabled, (enabled + 1) % 21 = phase ∧
    before + 154 ≤ enabled + lag ∧ enabled + lag ≤ elapsed

/-- Costs between consecutive boundaries. A warp leg starts at
the intro load. The flag levels start at first control. At a normal
flag exit take the earliest eligible load and carry any excess delay
into the next segment. Costs may depend on the whole prior play. -/
structure Direct (axe : Nat) where
  first : Nat
  warpOne : Nat
  four : Nat
  warpFour : Nat
  eight : Nat
  two : Nat
  three : Nat
  last : Nat
  runOne : Nat
  runFour : Nat
  grabTwo : Nat
  doorTwo : Nat
  grabThree : Nat
  doorThree : Nat
  opening : NormalRoute first
  toFour : Card 19 3 (542 + runOne + 48) warpOne
  firstCastle : SmallCastle 3584 3000 401 four
  toEight : Card 19 4 (542 + runFour + 48 + 27 + 48) warpFour
  secondCastle : ∃ load, SmallCastle 6000 5700 301 load ∧ Card 1 1 load eight
  bullet : ∃ load, ((Surface 3440 grabTwo ∧ Finish 401 grabTwo doorTwo load) ∨
    Pipe 3200 401 doorTwo load) ∧ Card 1 1 load two
  hammer : ∃ load, Surface 3408 grabThree ∧ Finish 301 grabThree doorThree load ∧
    Card 1 1 load three
  elapsed : first + warpOne + four + warpFour + eight + two + three + last ≤ axe

/-- No greedy prefix hypothesis. A slow split has to be paid for
by the remaining five segments together. -/
theorem joint (d : Direct axe) :
    7049 + d.warpOne + d.warpFour + d.two + d.three + d.last ≤ axe := by
  have a := normal_optimal.2 _ d.opening
  have b := four_one d.firstCastle
  obtain ⟨_,stage,_,grid,lo,hi⟩ := d.secondCastle
  have := eight_one stage
  have := d.elapsed
  omega

def Candidate (d : Direct axe) :=
  d.runOne ≤ 1272 ∨ d.runFour ≤ 1051 ∨
  (Surface 3440 d.grabTwo ∧ d.grabTwo ≤ 1477 ∧ d.doorTwo ≤ 96) ∨
  (d.doorThree ≤ 166 ∧ (125 ≤ d.doorThree → d.grabThree ≤ 1407)) ∨
  d.last ≤ 2643

theorem faster (d : Direct axe) (early : axe < 17865) : Candidate d := by
  have budget := joint d
  obtain ⟨_,gridA,loA,hiA⟩ := d.toFour
  obtain ⟨_,gridB,loB,hiB⟩ := d.toEight
  obtain ⟨loadC,levelC,_,gridC,loC,hiC⟩ := d.bullet
  obtain ⟨loadD,pathD,levelD,_,gridD,loD,hiD⟩ := d.hammer
  unfold Candidate
  by_cases c : loadC < 1977
  · exact .inr (.inr (.inl (eight_two levelC c)))
  by_cases e : loadD < 1935
  · exact .inr (.inr (.inr (.inl (eight_three pathD levelD e))))
  omega

/-- Use either detour argument. Only the surviving itinerary needs
the finer movement and clock hypotheses. -/
theorem shortlist (route : Trip 1 ws axe ∨ Path Early 1 ws axe)
    (project : ws = target → Nonempty (Direct axe)) (early : axe < 17865) :
    ws = target ∧ ∃ d : Direct axe, Candidate d := by
  have order : ws = target := by
    rcases route with run | run
    · exact forced run (by omega)
    · apply Classical.byContradiction
      intro other
      have := before_castle run other
      omega
  obtain ⟨d⟩ := project order
  exact ⟨order,d,faster d early⟩

end Speedrun.Warps
#print axioms Speedrun.Warps.shortlist
#print axioms Speedrun.Warps.joint

namespace Speedrun.Warps
open World11.Route

private def projection {n cost : Nat}
    (level : ∃ load, Surface 3440 n ∧ Finish 401 n 1 load ∧ Card 1 1 load cost) :
    Direct (15722 + cost) where
  first := 1942
  warpOne := 2037
  four := 2061
  warpFour := 1891
  eight := 3046
  two := cost
  three := 2101
  last := 2644
  runOne := 1280
  runFour := 588 + 476
  grabTwo := n
  doorTwo := 1
  grabThree := 1367
  doorThree := 173
  opening := World11.normal_optimal.1
  toFour := ⟨2034,by decide,by decide,by decide⟩
  firstCastle := four_one_optimal.1
  toEight := ⟨1887,by decide,by decide,by decide⟩
  secondCastle := ⟨2880,eight_one_optimal.1,3045,by decide,by decide,by decide⟩
  bullet := by
    obtain ⟨load,path,finish,card⟩ := level
    exact ⟨load,.inl ⟨path,finish⟩,card⟩
  hammer := ⟨1935,surface (by decide),⟨1817,0,by decide,prompt 1817⟩,
    2100,by decide,by decide,by decide⟩
  elapsed := by omega

def referenceSplits : Direct 17865 :=
  projection (n := 1496) (cost := 2143)
    ⟨1977,surface (by decide),⟨1868,0,by decide,prompt 1868⟩,
      2142,by decide,by decide,by decide⟩

/-- The relaxation cannot prove the full time. It grants a one-tick
door transition without establishing that a Bullet Bill is available
and aligned there. Keep the other seven segment costs fixed. -/
def earlyBullet : Direct 17844 :=
  projection (n := 1476) (cost := 2122)
    ⟨1956,surface (by decide),⟨1849,0,by decide,prompt 1849⟩,
      2121,by decide,by decide,by decide⟩

theorem counterexample : Trip 1 target 17844 ∧ Nonempty (Direct 17844) :=
  ⟨.via (a := 3812) (b := 14032) (.one (by decide)) (.inl (paid_iff.mpr (by decide)))
    (.via (a := 3957) (b := 10075) (.four (by decide)) (.inl (paid_iff.mpr (by decide)))
      (.axe (.inl (paid_iff.mpr (by decide))))), ⟨earlyBullet⟩⟩

end Speedrun.Warps
#print axioms Speedrun.Warps.referenceSplits
#print axioms Speedrun.Warps.counterexample
