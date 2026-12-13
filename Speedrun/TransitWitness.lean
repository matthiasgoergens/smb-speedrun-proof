import Speedrun.RecoveryScroll

namespace Speedrun.Warps.Skid.PadMotion.Transit
open Selector Selector.Background Skid.Scroll

/-- A return-only control witness, with choices at branches.
Neither the screen clamp nor unresolved external calls are allowed. -/
def returns (rom : ROM) (p : Nat) : Route → Bool
  | .ret => flow rom p == .ret
  | .next i tail =>
    match flow rom p with
    | .edges xs => match xs[i]? with
      | some (.pass,q) | some (.store _,q) => returns rom q tail
      | _ => false
    | _ => false
  | .call body tail =>
    match flow rom p with
    | .edges [(.call a,q)] => returns rom a body && returns rom q tail
    | _ => false
  | _ => false

/-- Choose stores of the values already in RAM. This tests the
control path independently of the overapproximated store values. -/
theorem returnTrace (ok : returns rom p route = true) (m : RAM) : Trace rom p m m false := by
  induction route generalizing p with
  | probe | enter => simp [returns] at ok
  | ret => exact .done (by simpa [returns] using ok)
  | next i tail ih =>
    simp only [returns] at ok
    split at ok <;> try contradiction
    rename_i xs d
    split at ok <;> try contradiction
    · rename_i q e
      exact .pass d (List.mem_of_getElem? e) (ih ok)
    · rename_i a q e
      have keep : write m ((a+0)%2048) (m (a%2048)) = m := by
        funext j
        simp [write]
        grind
      apply Trace.store d (List.mem_of_getElem? e) (Nat.zero_le _) (b := m (a%2048))
      rw [keep]
      exact ih ok
  | call body tail sub after =>
    simp only [returns] at ok
    split at ok <;> try contradiction
    rename_i a q d
    obtain ⟨first,last⟩ := Bool.and_eq_true _ _ |>.mp ok
    exact .call d (List.mem_singleton_self _) (sub first) (after last)

open Scroll.Route in
def control (rom : ROM) :=
  let lookup := steps 3 (.next 1 .ret)
  let horizontal := steps 17 (.call lookup
    (steps 5 (.next 1 (steps 8 (.next 1 (steps 6 .ret))))))
  let vertical := steps 16 (.next 1 (steps 5 (.next 1
    (steps 15 (.call lookup (steps 6 .ret))))))
  let scroll := steps 10 (.next 1 (steps 3
    (.call horizontal (steps 7 (.next 1 (steps 2 .ret))))))
  returns rom 0xaf93 scroll && returns rom 0xf1d7 (.call horizontal vertical) &&
  returns rom 0xe29c (steps 35 .ret) &&
  flow rom 0xb14c == .edges [(.call 0xaf93,0xb14f)] &&
  flow rom 0xb14f == .edges [(.call 0xf180,0xb152)] &&
  flow rom 0xb152 == .edges [(.call 0xf12a,0xb155)] &&
  flow rom 0xb155 == .edges [(.pass,0xb157)] &&
  flow rom 0xb157 == .edges [(.call 0xe29c,0xb15a)] &&
  flow rom 0xb15a == .edges [(.call 0xdc64,0xb15d)]

theorem witness (blocks : Blocks rom) (ok : control rom = true) (s : CPU) :
    Trace rom 0xb14c s.ram s.ram true := by
  simp only [control,Bool.and_eq_true,beq_iff_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨scroll,flags⟩,box⟩,a⟩,b⟩,c⟩,d⟩,e⟩,f⟩ := ok
  have sprite : Trace rom 0xf180 s.ram s.ram false := by
    refine .sprite s s 0 (m := s.ram) ?_ (returnTrace flags _) ?_
    · rw [blocks.saveY]; exact decide_eq_true ⟨rfl,rfl⟩
    rw [blocks.restoreY]; exact decide_eq_true rfl
  have rel : Trace rom 0xf12a s.ram s.ram false := by
    refine .rel s ?_
    rw [blocks.rel]; exact decide_eq_true rfl
  exact .call a (by simp) (returnTrace scroll _)
    (.call b (by simp) sprite
      (.call c (by simp) rel
        (.pass d (List.mem_singleton_self _)
          (.call e (by simp) (returnTrace box _)
            (.enter f (List.mem_singleton_self _) .background)))))

#print axioms witness
end Speedrun.Warps.Skid.PadMotion.Transit
