import Speedrun.ScoreBackground

namespace Speedrun.Selector.Score
open NES World11

structure Tick (r : ROM) (m n : RAM) extends Index.TickData r m n where
  player : (before 0x753).toNat ≤ 1
  vine : (before 0x398).toNat ≤ 83
  collision : Score.Execution r events before after

def Tick.project {r : ROM} (code : Score.Code r bg hs pcs) (t : Tick r m n) :
    Index.Tick r m n :=
  ⟨t.toTickData, projectBG code t.path t.normal (by
    intro i mem
    change i ∈ [0x753,0x398] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl|rfl
    · exact t.player
    · exact t.vine) t.collision⟩

structure Opening (r : ROM) (n : Nat) extends Index.OpeningData r n where
  calls : ∀ k < n, Tick r (ram k) (ram (k+1))

theorem pipe {r : ROM} (setup : Setup.Code r) (movement : MotionCode r)
    (code : Score.Code r bg hs pcs) (o : Opening r n)
    (arrived : atBonusPipe (coord (o.ram n)).toNat) : 368 ≤ n :=
  Index.pipe setup movement code.index
    ⟨o.toOpeningData,fun k h => Tick.project code (o.calls k h)⟩ arrived

end Speedrun.Selector.Score

#print axioms Speedrun.Selector.Score.pipe
