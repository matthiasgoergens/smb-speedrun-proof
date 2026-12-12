import Speedrun.Trigger
import Speedrun.WarpCursor

namespace Speedrun.Warps.Trigger
open WarpCursor

/-- From any reachable trigger record, the cursor returned by
initialisation itself gives a valid successor. No other trigger
can have fired, or remain live, if there is only one record. -/
theorem consume (cert : WarpRecord.checked (reader rom ptr skip) 0 stream = true)
    (safe : Safe loopRom base) (short : stream.length < 256)
    (budget : WarpGate.spawns stream ≤ 1)
    (prev : Trace loopRom base (reader rom ptr skip) r w col edge f i live n v)
    (candidate : skip i = some (k,true)) (slot : Fin 6) :
    n = 0 ∧ live = [] ∧ ∃ next, spawn rom ptr i slot.val = some next ∧
      Trace loopRom base (reader rom ptr skip) r w col edge f next (slot::live) n v := by
  have ok := (project cert safe short prev).2.1
  have step : reader rom ptr skip i = some (k,true) := by
    unfold reader at ok ⊢
    simp only [candidate]
    split
    · rfl
    · rename_i fail
      have bad : reader rom ptr skip i = some (0,false) := by
        simp [reader,candidate,fail]
      rcases WarpRecord.decode ok bad with
        ⟨_,_,_,_,_,_,h,_⟩ | ⟨_,_,_,_,_,_,h,_⟩ <;> contradiction
  have hit : Trace loopRom base (reader rom ptr skip) r w col edge f ((i+k)%256)
      (slot::live) n v := .consume prev step (some slot) (fun _ => rfl)
  have bound := WarpSpawn.account (project cert safe short hit).2.2
  simp only [List.length_cons] at bound
  exact ⟨by omega,List.length_eq_zero_iff.mp (by omega),_,(agrees step slot).2,hit⟩

end Speedrun.Warps.Trigger
#print axioms Speedrun.Warps.Trigger.consume
