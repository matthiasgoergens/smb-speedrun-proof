import Speedrun.IndexCap
import Speedrun.Setup
import Speedrun.AccelCutoff

namespace Speedrun.Selector.Index
open NES World11 World11.Accel

/-- The page-clear loop establishes the initial slot independently of
title screen RAM. The projection assumes that it survives until control. -/
def InitialSlot (r : ROM) (first : RAM) :=
  ∃ s, ∀ test : Byte → Bool,
    run r (.before 0x907d) (fun m => test (m 0x3ee)) 772 0x9071 s = test (first 0x3ee)

theorem initial_slot {r : ROM} (setup : Setup.Code r) (began : InitialSlot r m) :
    Slot m := by
  obtain ⟨s,h⟩ := began
  have eq := h (fun b => decide (b.toNat ≤ 1))
  rw [Setup.clear_page setup] at eq
  exact of_decide_eq_true (eq.symm.trans (by rfl))

theorem motion_slot {r : ROM} (code : MotionCode r)
    (air : Bool) (s : CPU) (x : Byte) (buttons : Fin 4)
    (filtered : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (right : (s.ram 0x456).toNat < 128) (test : Byte → Bool) :
    motion r air s x (fun b _ => test (b 0x3ee)) = test (s.ram 0x3ee) := by
  have travel (m : RAM) : moveCheck r {s with ram := m} x (fun b _ => test (b 0x3ee)) =
      test (m 0x3ee) := by
    rw [move_model code.entry code.move]
    unfold finalRAM
    split <;> rfl
  rw [motion_calls code.calls]
  split
  · simp only [travel]; unfold facing; split <;> rfl
  · have same (j : Nat) (h : j ≠ 0x33) : facing s.ram air j = s.ram j := by
      unfold facing
      split <;> simp [write,h]
    have mask' : (s.ram 12 &&& facing s.ram air 0x490).toNat = buttons.val := by
      rw [same _ (by decide)]; exact filtered
    have cap : (facing s.ram air 0x456).toNat < 128 := by
      rw [same _ (by decide)]; exact right
    rw [friction_model code.friction _ buttons _ mask' cap,travel]
    unfold facing
    split <;> rfl

/-- From the post-animation movement call to the next such call.
The intervening code is constrained only on the named projections. -/
structure TickData (r : ROM) (m n : RAM) where
  air : Bool
  cpu : CPU
  start : cpu.ram = m
  x : Byte
  buttons : Fin 4
  filtered : (cpu.ram 12 &&& cpu.ram 0x490).toNat = buttons.val
  bounded : (velocity cpu.ram).bounded false
  table : ∃ mode fast intro turn, limits cpu.ram = physics false mode fast intro turn
  left : 640 ≤ coord cpu.ram
  before : RAM
  after : RAM
  entry : ∀ test : Int → Int → Byte → Bool,
    motion r air cpu x (fun b _ => test (coord b) (signedByte (velocity b).speed) (b 0x3ee)) =
      test (coord before) (signedByte (velocity before).speed) (before 0x3ee)
  events : List Background.Event
  path : Background.Path r 0xdc64 events
  normal : BlockWrites.OrdinaryOrCoin events
  exitSlot : n 0x3ee = after 0x3ee
  exitX : coord n ≤ coord after

structure Tick (r : ROM) (m n : RAM) extends TickData r m n where
  collision : Execution r events before after

theorem tick {r : ROM} (movement : MotionCode r) (code : Code r bg hs pcs)
    (t : Tick r m n) (slot : Slot m) : coord n - coord m ≤ 640 ∧ Slot n := by
  rw [← t.start] at slot ⊢
  have right := (nextSpeed_bounded t.air t.cpu t.buttons t.bounded t.table).1
  have transfer := t.entry (fun _ _ b => decide (b.toNat ≤ 1))
  rw [motion_slot movement t.air t.cpu t.x t.buttons t.filtered right (fun b => decide (b.toNat ≤ 1))] at transfer
  have ready : Slot t.before := of_decide_eq_true (transfer.symm.trans (decide_eq_true slot))
  have result := cap movement code t.air t.cpu t.x t.buttons t.filtered t.bounded t.table
    t.left (fun f => t.entry (fun a b _ => f a b)) t.path t.normal ready t.collision
  have := t.exitX
  exact ⟨by omega,by unfold Slot; rw [t.exitSlot]; exact result.2⟩

structure OpeningData (r : ROM) (n : Nat) where
  ram : Nat → RAM
  path : Nat → Frame
  input : Nat → Input
  began : InitialSlot r (ram 0)
  start : path 0 = initial
  align : ∀ k ≤ n, (path k).x = coord (ram k)
  step : ∀ k < n, viable (k+1) (path (k+1)).x → k < 32 →
    path (k+1) = (path k).next (input k)
  floor : ∀ k < n, viable (k+1) (path (k+1)).x → k < 22 →
    (path k).air = true → (input k).air = false → Flat input k

structure Opening (r : ROM) (n : Nat) extends OpeningData r n where
  calls : ∀ k < n, Tick r (ram k) (ram (k+1))

theorem pipe {r : ROM} (setup : Setup.Code r) (movement : MotionCode r)
    (code : Code r bg hs pcs) (o : Opening r n)
    (arrived : atBonusPipe (coord (o.ram n)).toNat) : 368 ≤ n := by
  have slots (k : Nat) (le : k ≤ n) : Slot (o.ram k) := by
    induction k with
    | zero => exact initial_slot setup o.began
    | succ k ih => exact (tick movement code (o.calls k le) (ih (by omega))).2
  let candidate : Candidate n := {
    path := o.path, input := o.input, start := o.start, step := o.step, floor := o.floor
    cap := by
      intro k hk _
      rw [o.align _ hk,o.align _ (by omega)]
      exact (tick movement code (o.calls k hk) (slots k (by omega))).1 }
  apply candidate.lower
  change atBonusPipe (o.path n).x.toNat
  rw [o.align n (by omega)]
  exact arrived

end Speedrun.Selector.Index

#print axioms Speedrun.Selector.Index.pipe
