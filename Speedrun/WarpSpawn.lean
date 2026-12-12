import Speedrun.WarpRooms

namespace Speedrun.Warps.WarpSpawn
open WarpGate WarpRooms WarpEdges

/-- Within one room load track unread bytes, the live type $34 slots
(in any order), the activation count and the control byte. Omit stalls and other updates
that leave this projection unchanged. Allow arbitrary despawns and
lock changes. A row-14 transfer consumes three bytes even when its
second byte looks like an enemy. -/
inductive Play (stream : List Nat) (r : Room) (w col edge : Nat) :
    List Nat → List (Fin 6) → Nat → Nat → Prop where
  | load : Play stream r w col edge stream [] 0 0
  | skip (prev : Play stream r w col edge (a::b::tail) live n v)
      (data : a ≠ 255) (ordinary : a%16 ≠ 14) :
      Play stream r w col edge tail live n v
  | transfer (prev : Play stream r w col edge (a::b::c::tail) live n v)
      (row : a%16 = 14) :
      Play stream r w col edge tail live n v
  | spawn (prev : Play stream r w col edge (a::b::tail) live n v)
      (data : a ≠ 255) (ordinary : a%16 ≠ 14) (id : b%64 = 52) :
      Play stream r w col edge tail (slot::live) n v
  | drop (prev : Play stream r w col edge tail live n v) (loss : rest.Sublist live) :
      Play stream r w col edge tail rest n v
  | fire (prev : Play stream r w col edge tail (left ++ slot::right) n v) :
      Play stream r w col edge tail (left ++ right) (n+1) ((v+1)%256)
  | write (prev : Play stream r w col edge tail live n v)
      (member : Command.warp col ∈ r.commands) (bound : s ≤ edge) (call : Parsed s col) :
      Play stream r w col edge tail live n (text w r.area)

private theorem ordinary_count (data : a ≠ 255) (row : a%16 ≠ 14) (b : Nat)
    (tail : List Nat) : spawns (a::b::tail) =
      (if b%64 = 52 then 1 else 0) + spawns tail := by
  cases tail <;> simp [spawns,data,row]

theorem account (p : Play stream r w col edge tail live n v) :
    History (text w r.area) col edge n v ∧
      n + live.length + spawns tail ≤ spawns stream ∧
      (v ≤ n ∨ Command.warp col ∈ r.commands) ∧
      (w = 1 → Enemy r.commands edge n v) := by
  induction p with
  | load => exact ⟨.load,by simp,.inl (by decide),fun _ => .load⟩
  | skip _ data ordinary ih =>
    obtain ⟨h,b,src,one⟩ := ih
    rw [ordinary_count data ordinary] at b
    exact ⟨h,by omega,src,one⟩
  | @transfer a b c tail live n v prev row ih =>
    obtain ⟨h,budget,src,one⟩ := ih
    have data : a ≠ 255 := by omega
    simp [spawns,data,row] at budget
    exact ⟨h,budget,src,one⟩
  | spawn _ data ordinary id ih =>
    obtain ⟨h,b,src,one⟩ := ih
    simp only [ordinary_count data ordinary,id,↓reduceIte] at b
    exact ⟨h,by simp; omega,src,one⟩
  | drop _ loss ih =>
    obtain ⟨h,b,src,one⟩ := ih
    have := loss.length_le
    exact ⟨h,by omega,src,one⟩
  | fire _ ih =>
    obtain ⟨h,b,src,one⟩ := ih
    simp at b
    refine ⟨.bump h,by simp; omega,?_,fun e => .bump (one e)⟩
    rcases src with low | member
    · exact .inl (by omega)
    · exact .inr member
  | write _ member bound call ih =>
    obtain ⟨h,b,_,one⟩ := ih
    refine ⟨.write h bound call,b,.inr member,?_⟩
    intro e
    subst w
    exact .write (one rfl) member bound call

theorem once (p : Play stream r w col edge tail live n v)
    (count : spawns stream ≤ 1) : n ≤ 1 := by
  have := (account p).2.1
  omega

theorem active (p : Play stream r w col edge tail live n v)
    (budget : r.budget = spawns stream) (on : v ≠ 0) : Active r w edge v := by
  obtain ⟨h,b,src,_⟩ := account p
  exact ⟨on,n,by omega,col,h,src⟩

/-- Specialise to the alternative enemy accounting in the 1-2
camera and pipe proof. -/
theorem origin (p : Play stream r 1 col edge tail live n v)
    (commands : r.commands = layout) (count : spawns stream = 1) :
    Origin layout 1 edge v := by
  obtain ⟨_,b,_,one⟩ := account p
  rw [← commands]
  exact .inr ⟨n,by omega,one rfl⟩

theorem threshold (p : Play stream r 1 col edge tail live n v)
    (commands : r.commands = layout) (count : spawns stream = 1)
    (dest : destination v pixel = 4) : 2816 ≤ edge :=
  WarpGate.threshold ⟨v,pixel,origin p commands count,dest⟩

/-- With a second record the same slot can increment twice and
select World 8 without scrolling. -/
example (r : Room) : Play [7,52,7,52,255] r 1 0 0 [255] [] 2 2 ∧
    destination 2 44 = 8 := by
  have fire (tail : List Nat) (n v : Nat)
      (p : Play [7,52,7,52,255] r 1 0 0 (7::52::tail) [] n v) :
      Play [7,52,7,52,255] r 1 0 0 tail [] (n+1) ((v+1)%256) :=
    .fire (left := []) (right := []) (slot := 0)
      (.spawn p (by decide) (by decide) (by decide))
  exact ⟨fire _ 1 1 (fire _ 0 0 .load),by decide⟩

end Speedrun.Warps.WarpSpawn
#print axioms Speedrun.Warps.WarpSpawn.once
#print axioms Speedrun.Warps.WarpSpawn.threshold
#print axioms Speedrun.Warps.WarpSpawn.active
#print axioms Speedrun.Warps.WarpSpawn.origin
