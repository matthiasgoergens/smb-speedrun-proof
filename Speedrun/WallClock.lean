import Speedrun.WallMap
import Speedrun.ClearCPU
import Speedrun.WarpMeter
import Speedrun.FreezeSearch

namespace Speedrun.Warps.Skid.Draw
open Selector

/-- The other columns can supply any values in any subset of their rows. -/
inductive Rows (col : Nat) : RAM → RAM → Prop
  | start : Rows col m m
  | put (prev : Rows col m n) (i : Nat) (hi : i < 13) (v : Byte) :
      Rows col m (fun p => if p = address col i then v else n p)

theorem Rows.keep (rows : Rows col m n) (other : col ≠ 29) (hi : col < 61)
    (old : HistoryTo rom last m) : HistoryTo rom last n := by
  induction rows with
  | start => exact old
  | put _ i valid v ih =>
    apply HistoryTo.store ih
    right
    intro j l h
    unfold address
    omega

/-- Only column 29 needs the concrete renderer. -/
def Paint (rom : ROM) (col : Nat) (m n : RAM) : Prop :=
  if col = 29 then
    ∃ tiles, wall rom = some tiles ∧
      ∀ i v, tiles[i]? = some v → n (address col i) = BitVec.ofNat 8 v
  else Rows col m n

/-- The forward part of WarpGate.Meter with discarded scroll credit
and the block buffer carried along. Index by camera, remainder, loss,
column and task. Stalls are unrestricted. -/
inductive FieldTo (rom : ROM) (last : Fin 13) (initial : RAM → Prop) : Nat → Nat → Nat → Nat → Nat → RAM → Prop
  | load (start : initial m) : FieldTo rom last initial 0 0 0 24 0 m
  | scroll (prev : FieldTo rom last initial s r loss c t m) (credit : u + k = r + d) :
      FieldTo rom last initial (s+d) u (loss+k) c t m
  | batch (prev : FieldTo rom last initial s (r+32) loss c 0 m) (draw : Paint rom c m n) :
      FieldTo rom last initial s r loss c 7 n
  | tick (prev : FieldTo rom last initial s r loss c (t+1) m)
      (effect : if t = 3 then Paint rom c m n else m = n) :
      FieldTo rom last initial s r loss (if t%4 = 0 then c+1 else c) t n
  | edit (prev : FieldTo rom last initial s r loss c t m) (p : Nat) (v : Byte)
      (allowed : v = 0 ∨ ∀ i, 4 ≤ i → i ≤ last.val → p ≠ address 29 i) :
      FieldTo rom last initial s r loss c t (fun j => if j = p then v else m j)
  | restore (prev : FieldTo rom last initial s r loss c t m) (past : HistoryTo rom last saved) (p : Nat) :
      FieldTo rom last initial s r loss c t (fun j => if j = p then saved p else m j)

abbrev FieldFrom (rom : ROM) := FieldTo rom 10

abbrev Field (rom : ROM) := FieldFrom rom (fun _ => True)

def Seen (c t : Nat) := 29 < c ∨ (c = 29 ∧ t ≤ 3)

private theorem paintStep (paint : Paint rom c m n) (hi : c < 61)
    (old : 29 < c → HistoryTo rom last m) (lo : 29 ≤ c) : HistoryTo rom last n := by
  unfold Paint at paint
  split at paint
  · subst c
    obtain ⟨_,layout,copy⟩ := paint
    exact .drawn layout copy
  exact paint.keep (by omega) hi (old (by omega))

theorem FieldTo.balance (path : FieldTo rom last initial s r loss c t m) :
    WarpGate.Meter s r c t ∧ r + loss + 16*c + 16*((t+3)/4) = s + 384 := by
  induction path with
  | load _ => exact ⟨.load,rfl⟩
  | scroll _ credit ih => exact ⟨.scroll ih.1 (by omega),by omega⟩
  | batch _ _ ih => exact ⟨.batch ih.1,by omega⟩
  | tick _ _ ih => exact ⟨.tick ih.1,by split <;> omega⟩
  | edit | restore => assumption

theorem FieldTo.present (path : FieldTo rom last initial s r loss c t m) (early : s < 608)
    (seen : Seen c t) : HistoryTo rom last m := by
  unfold Seen at *
  induction path with
  | load _ => omega
  | scroll _ _ ih => exact ih (by omega) seen
  | batch prev draw ih =>
    have := prev.balance.2
    exact paintStep draw (by omega) (fun h => ih early (.inl h)) (by omega)
  | @tick s r loss c t m n prev effect ih =>
    have := prev.balance.2
    have phase := WarpGate.aligned prev.balance.1
    have small := WarpGate.valid prev.balance.1
    split at effect
    · subst t
      simp only [show 3 % 4 ≠ 0 by decide,↓reduceIte] at seen
      exact paintStep effect (by omega) (fun h => ih early (.inl h)) (by omega)
    subst n
    apply ih early
    split at seen <;> omega
  | edit _ _ _ ok ih => exact .store (ih early seen) _ _ ok
  | restore _ saved p ih => exact .restore (ih early seen) saved p

theorem FieldTo.ready (path : FieldTo rom last initial s r loss c t m) (early : s < 608)
    (paid : 96 + r + loss < s) : HistoryTo rom last m := by
  obtain ⟨meter,eq⟩ := path.balance
  have phase := WarpGate.aligned meter
  have small := WarpGate.valid meter
  apply path.present early
  unfold Seen
  omega

/-- At a proposed correction the earlier lead belongs to the
contact-free prefix. The actual camera can advance in the meantime.
The unspent and discarded credit together can total a full byte. -/
theorem FieldTo.impact (path : FieldTo rom last initial s r loss c t m)
    (prefixRun : FreezeSearch.Series x a lead 0)
    (cap : ∀ i < a, x (i+1) ≤ x i + 640)
    (hit : x (a+1) - x a ≤ 384) (left : 466*256 ≤ x (a+1))
    (camera : x a/256 - lead ≤ s) (visible : s ≤ pixel) (right : pixel < 474)
    (credit : r + loss ≤ 255) : HistoryTo rom last m := by
  have := (FreezeSearch.locate prefixRun cap).2.2.1 rfl
  apply path.ready (by omega)
  omega

open Selector.AreaCycle WarpGate

/-- Project one gate using the task and dispatch proofs. The buffer
is a separate projection. Only object calls can change it here. -/
theorem FieldTo.gate (code : AreaWrites.Code rom objects draws) (parser : AreaCycle.Code rom)
    (path : FieldTo rom last initial edge (s.ram 0x73d).toNat loss c (s.ram 0x71f).toNat m)
    (run : AreaWrites.Run rom s nextTask out)
    (effect : if dispatched s = 0x93fc then Paint rom c m n else m = n) :
    FieldTo rom last initial edge (remainder s) loss (columnAfter s c) nextTask.toNat n := by
  have small := WarpGate.valid path.balance.1
  obtain ⟨eff,_,run⟩ := AreaWrites.project code parser run small
  have eq := run (fun b _ => b == nextTask)
  rw [model parser s eff _ small] at eq
  by_cases gate : enters s = true
  · have enough : s.ram 0x71f = 0 → ((s.ram 0x73d)-32).toNat+32 = (s.ram 0x73d).toNat := by
      intro empty
      simp [enters,empty] at gate
      exact (show ∀ b : Byte, (b-32).msb = false → (b-32).toNat+32 = b.toNat
        by decide +kernel) _ gate.2
    simp [gate,outcome] at eq
    subst nextTask
    simp only [columnAfter,dispatched,remainder,gate,↓reduceIte,Bool.true_and] at effect ⊢
    generalize s.ram 0x71f = b at *
    have phases : b = 0 ∨ b = 1 ∨ b = 2 ∨ b = 3 ∨ b = 4 ∨ b = 5 ∨ b = 6 ∨ b = 7 :=
      (show ∀ x : Byte, x.toNat < 8 → x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨
        x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 by decide +kernel) b small
    rcases phases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · rw [← enough rfl] at path
      exact .batch path effect
    all_goals exact .tick path effect
  · simp [gate] at eq
    subst nextTask
    simp [dispatched,gate] at effect
    subst n
    simpa [columnAfter,dispatched,remainder,gate] using path

private theorem whole (i : Nat) : Meter (32*i) 0 (24+2*i) 0 := by
  induction i with
  | zero => exact .load
  | succ i ih =>
    have h : Meter (32*i+32) (0+32) (24+2*i) 0 := .scroll ih (by decide)
    have k := Meter.batch h
    rw [Nat.mul_succ,Nat.mul_succ,← Nat.add_assoc]
    exact .tick (.tick (.tick (.tick (.tick (.tick (.tick k))))))

/-- Boundary witnesses on the relaxed parser clock. A stalled gate
can still be before the draw at 351. At 608 a new draw aliases it. -/
theorem boundaries : (Meter 351 255 29 4 ∧ ¬ Seen 29 4) ∧
    Parsed 608 61 ∧ ∀ i, address 61 i = address 29 i := by
  have third : Meter 96 (0+32) 28 0 := .scroll (whole 2) (d := 32) (by decide)
  have waitAt : Meter 96 0 29 4 := .tick (.tick (.tick (.batch third)))
  have last : Meter 608 (0+32) 60 0 := .scroll (whole 18) (d := 32) (by decide)
  exact ⟨⟨.scroll waitAt (d := 255) (by decide),by simp [Seen]⟩,
    ⟨0,3,.tick (.tick (.tick (.tick (.batch last)))),.inr rfl⟩,fun _ => rfl⟩

/-- Buffer projection between the initial clear and player control.
Permit all 24 initial columns, in any order and with arbitrary tiles.
Only the buffer matters, so the other RAM bytes can change freely. -/
inductive Fresh (image : ROM) : RAM → Prop
  | reset (loop : RoomClear.loop image = true) (s : CPU) (x : Byte)
      (run : ∀ test : RAM → Bool, execute image (.rtsX 255) (fun u => test u.ram)
        (RoomClear.count s.y) 0x90cc s x [] = test m) : Fresh image m
  | prefill (prev : Fresh image m) (early : col < 24) (rows : Rows col m n) :
      Fresh image n
  | other (prev : Fresh image m) (same : ∀ j, 0x500 ≤ j → j < 0x6a0 → n j = m j) :
      Fresh image n

theorem Fresh.empty (start : Fresh image m) (i : Nat) (lo : 4 ≤ i) (hi : i < 13) :
    m (address 29 i) = 0 := by
  have bounds : 0x500 ≤ address 29 i ∧ address 29 i < 0x6a0 := by unfold address; omega
  induction start with
  | reset loop s x run =>
    have eq := run (fun n => n (address 29 i) == 0)
    exact beq_iff_eq.mp (eq.symm.trans (RoomClear.bufferExit loop s x _ bounds.1 bounds.2))
  | @prefill m col n prev early rows ih =>
    clear bounds prev
    induction rows with
    | start => exact ih
    | put _ j valid v step =>
      have diff : address 29 i ≠ address col j := by unfold address; omega
      simpa only [ite_eq_right diff] using step
  | other _ same ih => exact (same _ bounds.1 bounds.2).trans ih

private theorem Paint.keep (paint : Paint image c m n) (hi : c < 61)
    (old : HistoryTo image last m) : HistoryTo image last n := by
  unfold Paint at paint
  split at paint
  · subst c
    obtain ⟨_,layout,copy⟩ := paint
    exact .drawn layout copy
  exact paint.keep (by omega) hi old

/-- No lower bound on camera progress or task service is needed.
The initial buffer is blank here. A draw or a restore can supply
only a rendered tile as a nonzero value. -/
theorem FieldTo.fresh (path : FieldTo image last (Fresh image) edge r loss c t m)
    (early : edge < 608) : HistoryTo image last m := by
  induction path with
  | load start => exact .blank (fun i lo hi ↦ start.empty i lo (by omega))
  | scroll _ _ ih => exact ih (by omega)
  | batch prev draw ih =>
    have := prev.balance.2
    exact draw.keep (by omega) (ih early)
  | tick prev effect ih =>
    have := prev.balance.2
    split at effect
    · exact effect.keep (by omega) (ih early)
    subst_vars
    exact ih early
  | edit _ _ _ ok ih => exact .store (ih early) _ _ ok
  | restore _ saved p ih => exact .restore (ih early) saved p

#print axioms FieldTo.fresh

/-- The renderer and movement executor can be instantiated with
separate partial reads of the cartridge. The initial clear
allows arbitrary parser stalls and losses. With unknown initial
memory, use the service bound and on-screen position instead. -/
def Observation (rom : ROM) (s : CPU) (p h : Nat) :=
  s.ram 0x6d = 1 ∧ s.ram 0x86 = BitVec.ofNat 8 (p-256) ∧
  s.ram 0xeb = 14 ∧ s.ram 0xce = BitVec.ofNat 8 h ∧
  (h = 168 → s.ram 0x67d = 0xc2 → ∃ t, secondFoot rom (coinEntry t p) = true) ∧
  ∃ image edge r loss c t, Layout image ∧
    ((FieldFrom image (Fresh image) edge r loss c t s.ram ∧ edge < 608) ∨
      (Field image edge r loss c t s.ram ∧ edge ≤ p ∧ p ≤ edge+255 ∧ r+loss ≤ 110))

theorem observedArc (arc : ArcUsing (Observation rom) rom x a b) :
    ArcCoverage rom x a b := by
  apply arc.project
  rintro s p h lo hi ⟨page,pixel,index,height,foot,image,edge,r,loss,c,t,
    layout,trace⟩
  have history : History image s.ram := by
    rcases trace with ⟨path,early⟩ | ⟨path,left,right,limit⟩
    · exact path.fresh early
    exact path.ready (by omega) (by omega)
  exact history.probes layout page pixel index height foot

#print axioms observedArc
#print axioms FieldTo.gate
#print axioms FieldTo.impact
#print axioms boundaries

end Speedrun.Warps.Skid.Draw
