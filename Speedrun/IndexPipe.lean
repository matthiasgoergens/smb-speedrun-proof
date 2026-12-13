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

/-- Only the slot byte needs to agree between consecutive background
calls. The final call can still be in progress at the observation. -/
inductive SlotHistory (r : ROM) : RAM → Prop where
  | clear : InitialSlot r m → SlotHistory r m
  | next : SlotHistory r m → Background.Path r 0xdc64 es →
      BlockWrites.OrdinaryOrCoin es → Execution r es m n →
      n 0x3ee = u 0x3ee → SlotHistory r u

theorem SlotHistory.slot (setup : Setup.Code r) (code : Code r bg hs pcs)
    (h : SlotHistory r m) : Slot m := by
  induction h with
  | clear began => exact initial_slot setup began
  | next _ path normal run same ih =>
    unfold Slot
    rw [← same]
    exact (through code path normal ih run).2

/-- Observe the state inside BumpBlock, before the speed stores.
The X register is unconstrained on entry to the block handler. -/
def BumpEntry (r : ROM) (m : RAM) (x : Byte) :=
  ∃ first es tail before s t, SlotHistory r first ∧
    Background.Path r 0xdc64 (es ++ (.call 0xbced :: tail)) ∧
    Execution r es first before ∧ Prefix r 0xbda2 m t 0xbced before s ∧ t.x = x

theorem BumpEntry.slot (setup : Setup.Code r) (code : Code r bg hs pcs)
    (h : BumpEntry r m x) : x = 0 ∨ x = 1 := by
  obtain ⟨first,es,tail,before,s,t,history,path,events,run,rfl⟩ := h
  have ready := beforeHead code path (history.slot setup code) events
  have mem : 0xbced ∈ pcs := by
    have flow := code.blocks
    simp only [BlockWrites.checked,Bool.and_eq_true,List.contains_iff_mem] at flow
    exact flow.1.1.1
  have start : Fits (pre 0xbced false) before s := by
    change Fits {} before s
    refine ⟨?_,trivial,?_,?_,ready⟩ <;> simp <;> omega
  obtain ⟨c,bounds⟩ := run.fits code.blocks code.index code.jump mem false rfl start
  have small : t.x.toNat ≤ 1 := by cases c <;> exact bounds.1
  rw [← BitVec.toNat_inj,← BitVec.toNat_inj]
  change t.x.toNat = 0 ∨ t.x.toNat = 1
  omega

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

#print axioms Speedrun.Selector.Index.BumpEntry.slot
#print axioms Speedrun.Selector.Index.pipe
