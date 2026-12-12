import Speedrun.Background
import Speedrun.Impede

namespace Speedrun.Selector.Background
open NES

def Same (m n : RAM) :=
  coord m = coord n ∧ signedByte (velocity m).speed = signedByte (velocity n).speed

abbrev Helper := Nat → RAM → RAM → Prop

/-- Project a trace onto RAM. Store values and incoming CPU registers
are arbitrary. External tails other than the wall handler are excluded. -/
def effect (rom : ROM) (helper : Helper) (m n : RAM) : Event → Prop
  | .pass => n = m
  | .store a => ∃ b, n = write m (a % 2048) b
  | .call a | .transfer a =>
    if a = 0xdf4b then
      ∃ t : CPU, t.ram = m ∧ ∀ test : Int → Bool,
        check rom (fun r => test (coord r)) 36 0xdf4b t = test (coord n)
    else helper a m n

inductive Effects (rom : ROM) (helper : Helper) : List Event → RAM → RAM → Prop where
  | done : Effects rom helper [] m m
  | step : effect rom helper m n e → Effects rom helper es n z →
      Effects rom helper (e::es) m z

def Preserves (helper : Helper) :=
  ∀ a m n, quiet (.call a) = true → helper a m n → Same m n

private theorem unchanged {rom : ROM} {helper : Helper} (keep : Preserves helper)
    (allowed : quiet e = true) (run : effect rom helper m n e) : Same m n := by
  cases e with
  | pass => change n = m at run; subst n; exact ⟨rfl,rfl⟩
  | transfer => contradiction
  | call a =>
    have ne : a ≠ 0xdf4b := by intro eq; subst a; revert allowed; decide
    exact keep a m n allowed (by simpa [effect,ne] using run)
  | store a =>
    obtain ⟨b,rfl⟩ := run
    simp [quiet] at allowed
    simp [Same,coord,position,velocity,write] <;> grind

/-- Exclude coin, axe and climbing tails from the local cap. -/
def Ordinary (es : List Event) :=
  ∀ a, Event.transfer a ∈ es → a = 0xdf4b

def TailContract (helper : Helper) (es : List Event) :=
  ∀ a, Event.transfer a ∈ es → a = 0xdf4b ∨ ∀ m n, helper a m n → Same m n

private theorem project {rom : ROM} {helper : Helper} (keep : Preserves helper)
    (ok : Safe es) (normal : TailContract helper es) (run : Effects rom helper es m n) :
    Same m n ∨ ∃ t : CPU, Same m t.ram ∧ ∀ test : Int → Bool,
      check rom (fun r => test (coord r)) 36 0xdf4b t = test (coord n) := by
  induction ok generalizing m with
  | done => cases run; exact .inl ⟨rfl,rfl⟩
  | helper h _ ih =>
    cases run with
    | step first rest =>
      obtain ⟨pos,spd⟩ := unchanged keep h first
      rcases ih (fun a ha => normal a (List.mem_cons_of_mem _ ha)) rest with
        ⟨p,v⟩|⟨t,⟨p,v⟩,endTest⟩
      · exact .inl ⟨pos.trans p,spd.trans v⟩
      · exact .inr ⟨t,⟨pos.trans p,spd.trans v⟩,endTest⟩
  | wall =>
    cases run with
    | step first rest =>
      cases rest
      simp only [effect,↓reduceIte] at first
      obtain ⟨t,rfl,test⟩ := first
      exact .inr ⟨t,⟨rfl,rfl⟩,test⟩
  | @exit pc _ =>
    cases run with
    | step first rest =>
      cases rest
      simp only [effect] at first
      split at first
      · obtain ⟨t,rfl,test⟩ := first
        exact .inr ⟨t,⟨rfl,rfl⟩,test⟩
      · rename_i ne
        exact .inl ((normal pc (by simp)).resolve_left ne _ _ first)

theorem cap {rom : ROM} (code : MotionCode rom) (impede : ImpedeBlock rom)
    {pcs : List Nat} (cert : certificate rom pcs = true)
    (air : Bool) (s : CPU) (x : Byte) (buttons : Fin 4)
    (filtered : (s.ram 12 &&& s.ram 0x490).toNat = buttons.val)
    (bounded : (velocity s.ram).bounded false)
    (table : ∃ mode fast intro turn, limits s.ram = physics false mode fast intro turn)
    (left : 640 ≤ coord s.ram)
    {m n : RAM} (entry : ∀ test : Int → Int → Bool,
      motion rom air s x (fun r _ => test (coord r) (signedByte (velocity r).speed)) =
        test (coord m) (signedByte (velocity m).speed))
    {helper : Helper} (keep : Preserves helper)
    (path : Path rom 0xdc64 es) (normal : TailContract helper es)
    (run : Effects rom helper es m n) :
    coord n - coord s.ram ≤ 640 := by
  rcases project keep (safe cert path) normal run with ⟨pos,_⟩|⟨t,⟨pos,spd⟩,test⟩
  · have bound := motion_cap code air s x buttons filtered bounded table left
    have eq := entry (fun j _ => decide (j - coord s.ram ≤ 640))
    rw [pos] at eq
    exact of_decide_eq_true (eq.symm.trans bound)
  · have bound := motion_impede_cap code impede air s t x buttons filtered bounded table left
      (fun f => by rw [entry,pos,spd])
    exact of_decide_eq_true ((test (fun j => decide (j - coord s.ram ≤ 640))).symm.trans bound)

end Speedrun.Selector.Background

#print axioms Speedrun.Selector.Background.cap
