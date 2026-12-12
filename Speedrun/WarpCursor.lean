import Speedrun.WarpSpawn
import Speedrun.WarpRecord

namespace Speedrun.Warps.WarpCursor
open Speedrun.Selector WarpRooms WarpSpawn WarpGate

/-- The last part of the row-13 decoder. Allow every Y byte,
including offsets beyond the ordinary command terminator. -/
def mark (rom : ROM) (base : Nat) (s : CPU) (flag : Byte) (test : Byte → Bool) :=
  run rom (.before 0x95dd) (fun m => test (m 0x745)) 6 0x95d2
    (((s.store 0xe7 (BitVec.ofNat 8 base)).store 0xe8 (BitVec.ofNat 8 (base/256))).store
      0x745 flag)

/-- If the first branch fails to bypass loop processing, conservatively
allow a rewind, regardless of page, world, player position or state. -/
def bypass (rom : ROM) (s : CPU) (flag : Byte) :=
  run rom (.before 0xc12f) (fun _ => true) 3 0xc0cc (s.store 0x745 flag)

/-- Additional guard for World 1. Grant any flag and page, and
continue through the eleven-entry search when necessary. -/
def firstBypass (rom : ROM) (s : CPU) (flag : Byte) :=
  run rom (.before 0xc12f) (fun _ => true) 63 0xc0cc
    ((s.store 0x745 flag).store 0x75f 0)

structure Safe (rom : ROM) (base : Nat) : Prop where
  clear : ∀ s, mark rom base s 0 (· == 0) = true
  exit : ∀ s, bypass rom s 0 = true
  first : ∀ s f, firstBypass rom s f = true

/-- Model the enemy offset as a wrapping byte. Each cursor update
reads its record at that offset in the original stream. The final
three state indices are live slots, activations and warp control. -/
inductive Trace (rom : ROM) (base : Nat) (reader : WarpRecord.Reader) (r : Room) (w col edge : Nat) :
    Byte → Nat → List (Fin 6) → Nat → Nat → Prop where
  | load : Trace rom base reader r w col edge 0 0 [] 0 0
  | dirty (first : w = 1) : Trace rom base reader r w col edge f 0 [] 0 0
  | command (prev : Trace rom base reader r w col edge f i live n v)
      (s : CPU) (read : ∀ test, mark rom base s f test = test g) :
      Trace rom base reader r w col edge g i live n v
  | rewind (prev : Trace rom base reader r w col edge f i live n v)
      (s : CPU) (fail : bypass rom s f = false)
      (world : w = 1 → firstBypass rom s f = false) :
      Trace rom base reader r w col edge 0 0 [] n v
  | consume (prev : Trace rom base reader r w col edge f i live n v)
      (step : reader i = some (k,eligible)) (slot : Option (Fin 6))
      (allow : slot.isSome → eligible = true) :
      Trace rom base reader r w col edge f ((i+k)%256) (slot.toList ++ live) n v
  | drop (prev : Trace rom base reader r w col edge f i live n v) (loss : rest.Sublist live) :
      Trace rom base reader r w col edge f i rest n v
  | fire (prev : Trace rom base reader r w col edge f i (left ++ slot::right) n v) :
      Trace rom base reader r w col edge f i (left ++ right) (n+1) ((v+1)%256)
  | write (prev : Trace rom base reader r w col edge f i live n v)
      (member : Command.warp col ∈ r.commands) (bound : s ≤ edge) (call : Parsed s col) :
      Trace rom base reader r w col edge f i live n (text w r.area)

private theorem advance {stream : List Nat} (short : stream.length < 256)
    (read : stream.drop i = record ++ tail) (size : record.length = k) (pos : 0 < k) :
    stream.drop ((i+k)%256) = tail := by
  have := congrArg List.length read
  simp only [List.length_drop,List.length_append] at this
  rw [Nat.mod_eq_of_lt (by omega), ← List.drop_drop, read, ← size, List.drop_left]

theorem project {reader : WarpRecord.Reader} (cert : WarpRecord.checked reader 0 stream = true)
    (safe : Safe rom base) (short : stream.length < 256)
    (p : Trace rom base reader r w col edge f i live n v) :
    (f = 0 ∨ w = 1) ∧ WarpRecord.checked reader i (stream.drop i) = true ∧
      Play stream r w col edge (stream.drop i) live n v := by
  induction p with
  | load => exact ⟨.inl rfl,cert,.load⟩
  | dirty first => exact ⟨.inr first,cert,.load⟩
  | command _ s read ih =>
    rcases ih with ⟨clear|first,p⟩
    case inr => exact ⟨.inr first,p⟩
    rw [clear] at read
    have := safe.clear s
    rw [read] at this
    exact ⟨.inl (by simpa using this),p⟩
  | rewind _ s fail world ih =>
    rcases ih.1 with clear|first
    · rw [clear,safe.exit] at fail
      contradiction
    · have := world first
      rw [safe.first] at this
      contradiction
  | @consume f i live n v k eligible _ step slot allow ih =>
    obtain ⟨flag,ok,p⟩ := ih
    rcases WarpRecord.decode ok step with
      ⟨a,b,tail,read,data,row,rfl,rfl,next⟩ | ⟨a,b,c,tail,read,row,rfl,rfl,next⟩
    · have idx : i+2 < 256 := by
        have := congrArg List.length read
        simp at this
        omega
      rw [advance short (k := 2) (record := [a,b]) read rfl (by decide),Nat.mod_eq_of_lt idx]
      refine ⟨flag,next,?_⟩
      cases slot with
      | none => exact .skip (read ▸ p) data row
      | some slot => exact .spawn (read ▸ p) data row (by simpa using allow rfl)
    · have idx : i+3 < 256 := by
        have := congrArg List.length read
        simp at this
        omega
      rw [advance short (k := 3) (record := [a,b,c]) read rfl (by decide),Nat.mod_eq_of_lt idx]
      cases slot with
      | none => exact ⟨flag,next,.transfer (read ▸ p) row⟩
      | some slot => simp at allow
  | drop _ loss ih => exact ⟨ih.1,ih.2.1,.drop ih.2.2 loss⟩
  | fire _ ih => exact ⟨ih.1,ih.2.1,.fire ih.2.2⟩
  | write _ member bound call ih => exact ⟨ih.1,ih.2.1,.write ih.2.2 member bound call⟩

theorem once {reader : WarpRecord.Reader} (cert : WarpRecord.checked reader 0 stream = true)
    (safe : Safe rom base) (short : stream.length < 256) (budget : spawns stream ≤ 1) (p : Trace rom base reader r w col edge f i live n v) :
    n ≤ 1 :=
  WarpSpawn.once (project cert safe short p).2.2 budget

def single : WarpRecord.Reader := fun i => if i = 0 then some (2,true) else none

/-- Calibration. Let one object set the loop flag, and the relaxation
can consume the same single enemy record twice. -/
theorem reuse (s : CPU) (setFlag : ∀ test, mark rom base s 0 test = test 1)
    (loop : bypass rom s 1 = false) (r : Room) :
    Trace rom base single r 4 0 0 0 2 [] 2 2 ∧ destination 2 44 = 8 := by
  have go (n v : Nat) (p : Trace rom base single r 4 0 0 0 0 [] n v) :
      Trace rom base single r 4 0 0 0 2 [] (n+1) ((v+1)%256) :=
    .fire (left := []) (right := []) (slot := 0)
      (.consume (k := 2) (eligible := true) p rfl (some 0) (fun _ => rfl))
  exact ⟨go 1 1 (.rewind (.command (go 0 0 .load) s setFlag) s loop (by simp)),by decide⟩

end Speedrun.Warps.WarpCursor
#print axioms Speedrun.Warps.WarpCursor.once
#print axioms Speedrun.Warps.WarpCursor.reuse
#print axioms Speedrun.Warps.WarpCursor.project
