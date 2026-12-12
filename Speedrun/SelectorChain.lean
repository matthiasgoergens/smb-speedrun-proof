import Speedrun.JumpGate
import Speedrun.RunPost

namespace Speedrun.Selector

open World11.Accel NES

/-- The pad is split before testing whether A starts a new jump. -/
def readInput (m : RAM) : Input :=
  let a := m 0x6fc &&& 128
  let jump := m 0x70e == 0 && a != 0 && (a &&& m 13) == 0
  ⟨(m 0x6fc).toNat, m 0x1d == 0, m 0x1d != 0 || jump⟩

structure Ordinary (m : RAM) (f : Frame) : Prop extends Shared m f where
  engine : m 14 ≠ 11
  normal : m 14 ≠ 7
  land : m 0x74e ≠ 0
  dry : m 0x704 = 0
  free : m 0x1d ≠ 3
  timer : (m 0x783).toNat = f.timer - 1

def agrees (m : RAM) : Observation :=
  fun state speed area lr moving ab timer running engine face =>
    state == m 0x1d && speed == m 0x700 && area == m 0x74e && lr == m 12 &&
    moving == m 0x45 && ab == m 10 && timer == m 0x783 && running == m 0x703 &&
    engine == m 14 && face == m 0x33

private theorem air (m : RAM) :
    (entryImage (prepare m) 0x1d != 0) = (readInput m).air := by
  have bits : ((m 0x6fc &&& 192) &&& 128) = (m 0x6fc &&& 128) := by
    rw [BitVec.and_assoc]
    rfl
  have takeoff : launch (prepare m) =
      ((m 0x1d == 0) && m 0x70e == 0 && (m 0x6fc &&& 128) != 0 &&
        (m 0x6fc &&& 128 &&& m 13) == 0) := by
    simp only [prepare]
    split <;> rw [← bits] <;> rfl
  have same : prepare m 0x1d = m 0x1d := by unfold prepare; split <;> rfl
  unfold entryImage
  rw [takeoff]
  split <;> simp [write,readInput,same] <;> grind

theorem entry {m r : RAM} {f : Frame} (h : Ordinary m f)
    (matchRam : observe (agrees (entryImage (prepare m))) r = true) :
    SelectorEntry r f (readInput m) ∧ r 0x74e ≠ 0 ∧ r 14 ≠ 7 := by
  simp only [observe,agrees,Bool.and_eq_true,beq_iff_eq] at matchRam
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨state,speed⟩,area⟩,lr⟩,moving⟩,ab⟩,timer⟩,running⟩,engine⟩,face⟩ := matchRam
  have unchanged (j : Nat) (a : j ≠ 29) : entryImage (prepare m) j = prepare m j := by
    unfold entryImage
    split <;> simp [write,a]
  have old (j : Nat) (a : j ≠ 29) (b : j ≠ 10) (c : j ≠ 11) (d : j ≠ 12) :
      entryImage (prepare m) j = m j := by
    rw [unchanged j a]
    unfold prepare
    split <;> simp [write,b,c,d]
  obtain ⟨dir,button⟩ := inputs m (readInput m) rfl (by simp [readInput])
  refine ⟨⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩,?_,?_⟩
  · rw [speed,old _ (by decide) (by decide) (by decide) (by decide)]; exact h.absolute
  · rw [running,old _ (by decide) (by decide) (by decide) (by decide)]; exact h.running
  · rw [moving,old _ (by decide) (by decide) (by decide) (by decide)]; exact h.moving
  · rw [face,old _ (by decide) (by decide) (by decide) (by decide)]; exact h.face
  · rw [timer,old _ (by decide) (by decide) (by decide) (by decide)]; exact h.timer
  · rw [lr,unchanged _ (by decide)]; exact dir
  · rw [ab,unchanged _ (by decide)]; exact button
  · rw [state]; exact air m
  · rw [area,old _ (by decide) (by decide) (by decide) (by decide)]; exact h.land
  · rw [engine,old _ (by decide) (by decide) (by decide) (by decide)]; exact h.normal

theorem toSelector_mono (rom : ROM) (s t u : CPU) (p q : RAM → Bool)
    (weaken : ∀ r, p r = true → q r = true) :
    toSelector rom s t u p = true → toSelector rom s t u q = true := by
  unfold toSelector
  apply run_mono
  intro m
  apply run_mono
  intro r
  exact run_mono _ _ p q weaken _ _ _

/-- From the saved pad and pre-movement RAM through the selector's RTS.
Each call may start with arbitrary register values. -/
theorem chain {rom : ROM} (pad : PadBlock rom) (crouch : CrouchBlock rom)
    (jump : JumpGate rom) (select : Selector rom)
    (s t u v : CPU) (f : Frame) (h : Ordinary s.ram f) :
    let i := readInput s.ram
    let p := physics false (f.mode i) f.fast false f.turn
    toSelector rom s t u (fun r =>
      check rom (fun m => both
        (equal (m 0x783) (BitVec.ofNat 8 (if f.refresh i then 10 else f.timer - 1)))
        (both (equal (m 0x450) ⟨p.left⟩) (both (equal (m 0x456) ⟨p.right⟩)
        (both (equal (m 0x702) (BitVec.ofNat 8 p.adder))
          (equal (m 0x701) (BitVec.ofNat 8 (p.adder / 256)))))))
        48 0xb51c {v with ram := r}) = true := by
  let test := agrees (entryImage (prepare s.ram))
  have ok : toSelector rom s t u (observe test) = true := by
    rw [toSelector_exact pad crouch jump s t u test h.engine h.land h.dry h.free]
    simp [observe,test,agrees]
  refine toSelector_mono rom s t u (observe test) _ ?_ ok
  intro r agree
  obtain ⟨e,land,normal⟩ := entry h agree
  exact selector_model select e land normal v.a v.y v.zero v.carry v.negative

end Speedrun.Selector

#print axioms Speedrun.Selector.chain
