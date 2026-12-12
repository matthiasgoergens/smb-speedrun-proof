import Speedrun.FrictionModel
import Speedrun.MoveModel

namespace Speedrun.Selector

/-- Ground execution after animation returns, air execution after the
vertical force selection, and the JSR following each friction call. -/
structure MotionCalls (rom : ROM) : Prop where
  ground : ∀ (s : CPU) (post : MoveTest),
    execute rom (.call 0xb363 0xb5cc) (fun t => post t.ram t.a) 4 0xb35d s 0 [] =
      choose (equal (s.ram 12) 0) (post s.ram (s.ram 12))
        (post (write s.ram 0x33 (s.ram 12)) (s.ram 12))
  air : ∀ (s : CPU) (post : MoveTest),
    execute rom (.call 0xb3b0 0xb5cc) (fun t => post t.ram t.a) 3 0xb3ac s 0 [] =
      choose (equal (s.ram 12) 0) false (post s.ram (s.ram 12))
  coast : ∀ (s : CPU) (post : MoveTest),
    execute rom (.call 0xb3b3 0xbf09) (fun t => post t.ram t.a) 3 0xb3ac s 0 [] =
      choose (equal (s.ram 12) 0) (post s.ram (s.ram 12)) false
  move : ∀ s post (air : Bool),
    let pc := if air then 0xb3b3 else 0xb366
    run rom (.call pc 0xbf09) post 1 pc s = post s.ram

def motion (rom : ROM) (air : Bool) (s : CPU) (x : Byte) (post : MoveTest) :=
  let travel := fun r => moveCheck rom {s with ram := r} x post
  let pc := if air then 0xb3b3 else 0xb366
  let after := fun r => run rom (.call pc 0xbf09) travel 1 pc {s with ram := r}
  let applyForce := fun t : CPU => check rom after 40 0xb5cc {s with ram := t.ram, a := t.a}
  if air then
    if s.ram 12 = 0 then
      execute rom (.call 0xb3b3 0xbf09) (fun t => travel t.ram) 3 0xb3ac s 0 []
    else execute rom (.call 0xb3b0 0xb5cc) applyForce 3 0xb3ac s 0 []
  else execute rom (.call 0xb363 0xb5cc) applyForce 4 0xb35d s 0 []

def facing (m : RAM) (air : Bool) :=
  if air ∨ m 12 = 0 then m else write m 0x33 (m 12)

/-- Register choices across the calls are immaterial. The direction
byte from LDA is passed to friction even on a ground release. -/
theorem motion_calls {rom : ROM} (code : MotionCalls rom)
    (air : Bool) (s : CPU) (x : Byte) (post : MoveTest) :
    let r := facing s.ram air
    let travel := fun m => moveCheck rom {s with ram := m} x post
    motion rom air s x post =
      if air ∧ s.ram 12 = 0 then travel r
      else check rom travel 40 0xb5cc {s with ram := r, a := s.ram 12} := by
  have next (m : RAM) := code.move {s with ram := m}
    (fun r => moveCheck rom {s with ram := r} x post) air
  simp only [motion,next]
  cases air
  · rw [code.ground s (fun r a => check rom
      (fun m => moveCheck rom {s with ram := m} x post) 40 0xb5cc {s with ram := r,a := a})]
    simp [choose,equal,facing]
    split <;> rfl
  · by_cases zero : s.ram 12 = 0
    · simp only [zero,↓reduceIte]
      rw [code.coast s (fun m _ => moveCheck rom {s with ram := m} x post)]
      simp [choose,equal,facing,zero]
    · simp only [zero,↓reduceIte]
      rw [code.air s (fun r a => check rom
        (fun m => moveCheck rom {s with ram := m} x post) 40 0xb5cc {s with ram := r,a := a})]
      simp [choose,equal,facing]
      exact fun _ => zero

end Speedrun.Selector
