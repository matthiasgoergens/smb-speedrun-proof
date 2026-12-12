import Speedrun.Dash
import Speedrun.World11

namespace Speedrun.World11.Dash

/-- Reference QuickNES projection. Beyond step 32 the model reads only
position, so erase velocity and facing there. -/
def witness (n : Nat) : Sample :=
  match n with
  | 0 => ⟨10240, 0, .right⟩
  | 1 => ⟨10256, 304, .other⟩
  | 2 => ⟨10288, 608, .jump⟩
  | 3 => ⟨10336, 912, .jump⟩
  | 4 => ⟨10400, 1216, .jump⟩
  | 5 => ⟨10480, 1520, .jump⟩
  | 6 => ⟨10592, 1824, .jump⟩
  | 7 => ⟨10720, 2128, .jump⟩
  | 8 => ⟨10864, 2432, .jump⟩
  | 9 => ⟨11024, 2736, .jump⟩
  | 10 => ⟨11200, 3040, .jump⟩
  | 11 => ⟨11408, 3344, .jump⟩
  | 12 => ⟨11632, 3648, .jump⟩
  | 13 => ⟨11872, 3952, .jump⟩
  | 14 => ⟨12128, 4256, .jump⟩
  | 15 => ⟨12400, 4560, .jump⟩
  | 16 => ⟨12704, 4864, .jump⟩
  | 17 => ⟨13024, 5168, .jump⟩
  | 18 => ⟨13360, 5472, .jump⟩
  | 19 => ⟨13712, 5776, .jump⟩
  | 20 => ⟨14080, 6080, .jump⟩
  | 21 => ⟨14464, 6384, .jump⟩
  | 22 => ⟨14848, 6384, .jump⟩
  | 23 => ⟨15264, 6840, .right⟩
  | 24 => ⟨15680, 6688, .other⟩
  | 25 => ⟨16112, 7144, .jump⟩
  | 26 => ⟨16576, 7600, .jump⟩
  | 27 => ⟨17072, 8056, .jump⟩
  | 28 => ⟨17600, 8512, .jump⟩
  | 29 => ⟨18160, 8968, .jump⟩
  | 30 => ⟨18736, 9424, .jump⟩
  | 31 => ⟨19344, 9880, .jump⟩
  | 32 => ⟨19984, 10336, .jump⟩
  | 363 => ⟨231808, 0, .right⟩
  | 364 => ⟨232400, 0, .right⟩
  | 365 => ⟨232960, 0, .right⟩
  | 366 => ⟨233504, 0, .right⟩
  | 367 => ⟨234016, 0, .right⟩
  | 368 => ⟨234512, 0, .right⟩
  | _ => ⟨19984 + 640 * ((n : Int) - 32), 0, .right⟩

set_option maxRecDepth 4096 in
private theorem prefix_ok :
    (List.range 368).all (fun k => decide (Step k (witness k) (witness (k+1)))) = true := by
  decide

theorem witness_steps (k : Nat) (hk : k < 368) :
    Step k (witness k) (witness (k+1)) := by
  exact of_decide_eq_true (List.all_eq_true.mp prefix_ok k (List.mem_range.mpr hk))

def Arrival (n : Nat) : Prop :=
  ∃ path : Nat → Sample, (path 0).x = 10240 ∧ (path 0).v = 0 ∧
    (∀ k < n, Step k (path k) (path (k+1))) ∧ atBonusPipe (path n).x.toNat

theorem pipe_optimal : Arrival 368 ∧ ∀ n, Arrival n → 368 ≤ n := by
  constructor
  · exact ⟨witness, rfl, rfl, witness_steps, by unfold atBonusPipe; decide⟩
  · rintro n ⟨path, start, rest, steps, pipe⟩
    have lo := ((atBonusPipe_iff _).mp pipe).1
    exact pipe_bound path n (by omega) (by omega) steps (by omega)

end Speedrun.World11.Dash

#print axioms Speedrun.World11.Dash.pipe_optimal
