import Speedrun.WarpEdges

namespace Speedrun.Warps.WarpRooms
open WarpGate WarpEdges

/-- The third byte tags a transfer with the zero-based world.
Bit 7 of the area pointer does not participate in room selection. -/
def transfers : List Nat → List (Nat × Nat)
  | [] | [_] => []
  | a :: b :: rest =>
    if a = 255 then [] else
    if a%16 = 14 then
      match rest with
      | [] => []
      | c :: tail => (c/32+1,b%128) :: transfers tail
    else transfers rest

structure Room where
  area : Nat
  commands : List Command
  budget : Nat
  exits : List (Nat × Nat)

def decode (area : Nat) (objects enemies : List Nat) : Room :=
  ⟨area,scan objects 0,spawns enemies,transfers enemies⟩

def permitted (p : Nat × Nat) : Bool :=
  match p.2 with
  | 0x40 => p.1 == 1
  | 0x41 | 0x2f => p.1 == 4
  | a => decide (a < 3 ∨ (32 ≤ a ∧ a < 54) ∨ a = 66 ∨ (96 ≤ a ∧ a < 102))

def plain : Command → Bool
  | .lock _ => true
  | .warp _ => false

def valid (r : Room) : Bool :=
  r.exits.all permitted &&
    match r.area with
    | 0x40 => decide (r.commands = layout ∧ r.budget = 1)
    | 0x41 => decide (r.commands = [.lock 196,.warp 230] ∧ r.budget = 1)
    | 0x2f => decide (r.commands = [.warp 70] ∧ r.budget = 0)
    | _ => r.commands.all plain && r.budget == 0

/-- An ordinary stage load, or any tagged transfer from any room.
Allow the parser to skip any number of intermediate records. -/
def Load (starts : List (Nat × Nat)) (rooms : List Room) (w a : Nat) :=
  (w,a) ∈ starts ∨ ∃ r ∈ rooms, (w,a) ∈ r.exits

def text (w a : Nat) := if w = 1 then 4 else if a/32 = 1 then 6 else 5

/-- The register starts cleared on each load. A value larger than
the total spawn budget requires a text write from this room. -/
def Active (r : Room) (w edge v : Nat) :=
  v ≠ 0 ∧ ∃ n ≤ r.budget, ∃ col,
    History (text w r.area) col edge n v ∧ (v ≤ n ∨ .warp col ∈ r.commands)

variable {starts : List (Nat × Nat)} {rooms : List Room} {r : Room}

theorem source (a : starts.all permitted = true) (b : rooms.all valid = true)
    (load : Load starts rooms w r.area) (mem : r ∈ rooms) (active : Active r w edge v) :
    (w = 1 ∧ (v = 1 ∨ v = 4 ∨ v = 5)) ∨
    (w = 4 ∧ (v = 1 ∨ v = 5 ∨ v = 6)) := by
  have allowed : permitted (w,r.area) = true := by
    rcases load with root | ⟨s,hs,h⟩
    · exact List.all_eq_true.mp a _ root
    have ok := List.all_eq_true.mp b _ hs
    exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 _ h
  have ok := List.all_eq_true.mp b _ mem
  unfold valid at ok
  have kind := (Bool.and_eq_true_iff.mp ok).2
  obtain ⟨on,n,few,col,history,origin⟩ := active
  have range := values history (by
    split at kind <;> simp at kind <;> omega) (by unfold text; split <;> (first | decide | split <;> decide))
  split at kind
  · rename_i eq
    simp [permitted,eq] at allowed
    simp [text,allowed] at range
    simp at kind
    omega
  · rename_i eq
    simp [permitted,eq] at allowed
    simp [text,allowed,eq] at range
    simp at kind
    omega
  · rename_i eq
    simp [permitted,eq] at allowed
    simp [text,allowed,eq] at range
    simp at kind
    omega
  · simp at kind
    rcases origin with h | h
    · omega
    have := kind.1 _ h
    contradiction

theorem hop (a : starts.all permitted = true) (b : rooms.all valid = true)
    (load : Load starts rooms w r.area) (mem : r ∈ rooms) (active : Active r w edge v) :
    Hop w (destination v pixel) := by
  rcases source a b load mem active with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · apply Hop.one
    rcases h with rfl|rfl|rfl <;> simp [destination,table] <;> split <;> try split
    all_goals decide
  · apply Hop.four
    rcases h with rfl|rfl|rfl <;> simp [destination,table] <;> split <;> try split
    all_goals decide

/-- If the underground pipe itself selects World 8, the history
must include the late text command. Refund the intermediate load. -/
theorem underground_time (ok : valid r = true) (area : r.area = 0x41)
    (active : Active r 4 edge v) (dest : destination v pixel = 8)
    (travel : Travel 640 (edge-40) ticks) : 1316 ≤ ticks := by
  obtain ⟨on,n,few,col,history,origin⟩ := active
  simp [valid,area] at ok
  have budget : n ≤ 1 := by omega
  rcases origin with low | member
  · have : v = 1 := by omega
    subst v
    simp [destination,table] at dest
    split at dest <;> try split at dest
    all_goals simp at dest
  · rw [ok.2.1] at member
    simp at member
    subst col
    rw [area] at history
    exact late ⟨edge,v,pixel,⟨n,budget,history⟩,dest,travel⟩

/-- Untagged warp sources and transfers with the wrong world tag
must be rejected even when the high bit of the pointer is set. -/
example : valid (decode 0 [] [14,0xaf,96,255]) = true ∧
    valid (decode 0 [] [14,0xaf,0,255]) = false ∧
    valid (decode 0 [13,0x45,253] []) = false ∧
    valid (decode 0 [] [0,0x34,255]) = false := by decide

end Speedrun.Warps.WarpRooms
#print axioms Speedrun.Warps.WarpRooms.hop
#print axioms Speedrun.Warps.WarpRooms.underground_time
