import Speedrun.PadModel

namespace Speedrun.Selector

/-- What the horizontal selector reads before writing its results. -/
abbrev Observation := Byte → Byte → Byte → Byte → Byte → Byte → Byte → Byte → Byte → Byte → Bool

def observe (test : Observation) (m : RAM) :=
  test (m 0x1d) (m 0x700) (m 0x74e) (m 0xc) (m 0x45) (m 0xa)
    (m 0x783) (m 0x703) (m 0xe) (m 0x33)

def launch (m : RAM) : Bool :=
  m 0x1d == 0 && m 0x70e == 0 && (m 10 &&& 128) != 0 && (m 10 &&& 128 &&& m 13) == 0

def JumpGate (rom : ROM) : Prop :=
  ∀ (m : RAM) (a y : Byte) (z c n : Bool) (test : Observation)
    (_land : m 0x704 = 0) (_free : m 0x1d ≠ 3),
    run rom (.before 0xb51c) (observe test) 80 0xb450 ⟨m,a,y,z,c,n⟩ =
      if launch m then observe test (write m 0x1d 1) else observe test m

def CrouchBlock (rom : ROM) : Prop :=
  ∀ (s : CPU) (post : RAM → Bool),
    run rom (.call 0xb33b 0xb450) post 10 0xb329 s =
    let m := s.ram
    choose (inv (equal (m 0x754) 0)) (post (write m 0x714 0))
      (choose (inv (equal (m 0x1d) 0)) (post m) (post (write m 0x714 (mask (m 11) 4))))

/-- Compose at the two JSR boundaries. Stack writes are omitted and
registers may be arbitrary on entry to each callee. -/
def toSelector (rom : ROM) (s t u : CPU) (post : RAM → Bool) :=
  run rom (.call 0xb12b 0xb329) (fun m =>
    run rom (.call 0xb33b 0xb450) (fun r =>
      run rom (.before 0xb51c) post 80 0xb450 {u with ram := r})
      10 0xb329 {t with ram := m}) 32 0xb0e9 s

/-- A representative RAM image for the ten fields read by the selector. -/
def entryImage (m : RAM) :=
  if launch m then write m 0x1d 1 else m

private theorem crouch_irrelevant (m : RAM) (v : Byte) (test : Observation) :
    observe test (entryImage (write m 0x714 v)) = observe test (entryImage m) := by
  unfold entryImage
  rw [show launch (write m 0x714 v) = launch m from rfl]
  split <;> rfl

theorem toSelector_exact {rom : ROM} (pad : PadBlock rom) (crouch : CrouchBlock rom)
    (jump : JumpGate rom) (s t u : CPU) (test : Observation)
    (engine : s.ram 14 ≠ 11) (land : s.ram 0x74e ≠ 0)
    (dry : s.ram 0x704 = 0) (free : s.ram 0x1d ≠ 3) :
    toSelector rom s t u (observe test) = observe test (entryImage (prepare s.ram)) := by
  unfold toSelector
  rw [prepare_exact pad s engine land,crouch]
  have dry' : prepare s.ram 0x704 = 0 := by
    unfold prepare
    split <;> exact dry
  have free' : prepare s.ram 0x1d ≠ 3 := by
    unfold prepare
    split <;> exact free
  have step (m : RAM) (d : m 0x704 = 0) (f : m 0x1d ≠ 3) :
      run rom (.before 0xb51c) (observe test) 80 0xb450 {u with ram := m} =
      observe test (entryImage m) := by
    rw [jump m _ _ _ _ _ test d f]
    unfold entryImage
    split <;> rfl
  simp only [choose]
  split
  · exact (step (write (prepare s.ram) 0x714 0) dry' free').trans (crouch_irrelevant _ _ _)
  split
  · exact step _ dry' free'
  · exact (step (write (prepare s.ram) 0x714 (mask (prepare s.ram 11) 4)) dry' free').trans
      (crouch_irrelevant _ _ _)

end Speedrun.Selector
