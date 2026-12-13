import Speedrun.RawRecovery

namespace Speedrun.Warps.Skid.PadMotion
open Selector NES World11.Accel

private theorem weaker (code : MotionCode rom) (air : Bool) (s : CPU) (reg : Byte)
    {p q : MoveTest} (h : ∀ m a, p m a = true → q m a = true) :
    motion rom air s reg p = true → motion rom air s reg q = true := by
  rw [motion_calls code.calls,motion_calls code.calls]
  split
  · exact execute_mono _ _ _ _ (fun t ↦ h t.ram t.a) _ _ _ _ _
  apply run_mono
  intro m
  exact execute_mono _ _ _ _ (fun t ↦ h t.ram t.a) _ _ _ _ _

/-- Before the first acceleration the saved magnitude can be arbitrary.
Even then animation either keeps the packed speed or clears both bytes. -/
private theorem animated (code : Animation rom) (air : Bool) (s : CPU)
    (seen : before rom air s post = true) :
    ∃ m, (velocity m = velocity s.ram ∨ velocity m = ⟨0,0⟩) ∧ post m = true := by
  unfold before at seen
  split at seen
  · exact ⟨_,.inl rfl,seen⟩
  have ok := code s.ram s.a s.y s.zero s.carry s.negative _ _ _ _ rfl rfl rfl rfl
  obtain ⟨m,matchRam,done⟩ := run_shared ok seen
  simp only [both,equal,Bool.and_eq_true,beq_iff_eq] at matchRam
  refine ⟨m,?_,done⟩
  unfold velocity
  rw [matchRam.2.2.1,matchRam.2.2.2]
  split <;> simp

private theorem tableBytes (run fast turn : Bool) (m : RAM)
    (l : m 0x450 = if run then 216 else 232)
    (r : m 0x456 = if run then 40 else 24)
    (lo : m 0x702 = if turn then (if run then 200 else if fast then 160 else 48)
      else if run then 228 else if fast then 208 else 152)
    (hi : m 0x701 = if turn then 1 else 0) :
    ∃ p h t, p ≠ Pace.swim ∧ limits m = physics false p h false t := by
  refine ⟨if run then .run else .walk,fast,turn,by split <;> decide,?_⟩
  unfold limits
  rw [l,r,lo,hi]
  cases run <;> cases fast <;> cases turn <;> rfl

theorem loose (code : Code rom) (s t u r a h : CPU) (reg : Byte)
    (engine : s.ram 14 ≠ 11) (normal : s.ram 14 ≠ 7) (land : s.ram 0x74e ≠ 0)
    (dry : s.ram 0x704 = 0) (free : s.ram 0x1d ≠ 3)
    (seen : play rom s t u r a h reg post = true) :
    ∃ m air, (velocity m = velocity s.ram ∨ velocity m = ⟨0,0⟩) ∧
      (∃ p fast turn, p ≠ Pace.swim ∧ limits m = physics false p fast false turn) ∧
      (m 12).toNat < 4 ∧ m 0x700 = s.ram 0x700 ∧ m 0x70e = s.ram 0x70e ∧
      coord m = coord s.ram ∧ motion rom air {h with ram := m} reg post = true := by
  let test : Observation := fun _ _ area lr _ _ _ _ mode _ ↦
    decide (area ≠ 0 ∧ lr.toNat < 4 ∧ mode ≠ 7)
  have ok : toSelector rom s t u (observe test) = true := by
    rw [toSelector_exact code.pad code.crouch code.jump s t u test engine land dry free]
    have dir := (inputs s.ram (readInput s.ram) rfl (by simp [readInput])).1
    have small : (prepare s.ram 12).toNat < 4 := by rw [dir]; exact Fin.isLt _
    have area : prepare s.ram 0x74e ≠ 0 := by unfold prepare; split <;> exact land
    have mode : prepare s.ram 14 ≠ 7 := by unfold prepare; split <;> exact normal
    unfold observe test entryImage
    split <;> exact decide_eq_true ⟨area,small,mode⟩
  unfold play at seen
  obtain ⟨raw,matchRam,run⟩ := toSelector_shared ok seen
  simp only [observe,test,decide_eq_true_eq] at matchRam
  have verified := code.select raw r.a r.y r.zero r.carry r.negative matchRam.1
    _ _ _ _ _ _ _ _ rfl rfl rfl rfl rfl rfl rfl rfl
  obtain ⟨table,bytes,next⟩ := run_shared verified run
  simp only [Bool.and_eq_true] at next
  simp only [both,equal,Bool.and_eq_true,beq_iff_eq,ite_eq_right matchRam.2.2] at bytes
  obtain ⟨_,left,right,lo,hi⟩ := bytes
  obtain ⟨anim,vel,final⟩ := animated code.animate _ {a with ram := s.ram} next.2
  exact ⟨join s.ram raw table anim,_,vel,tableBytes _ _ _ table left right lo hi,
    matchRam.2.1,rfl,rfl,rfl,final⟩

theorem play_weaker (code : MotionCode rom) (s t u r a h : CPU) (reg : Byte)
    {p q : MoveTest} (imp : ∀ m a, p m a = true → q m a = true) :
    play rom s t u r a h reg p = true → play rom s t u r a h reg q = true := by
  apply toSelector_mono
  intro raw
  apply run_mono
  intro table
  simp only [Bool.and_eq_true]
  rintro ⟨ok,seen⟩
  refine ⟨ok,?_⟩
  unfold before at seen ⊢
  split <;> rename_i cond <;> simp only [cond,↓reduceIte,Bool.false_eq_true] at seen ⊢
  · exact weaker code _ _ _ imp seen
  exact run_mono _ _ _ _ (fun _ ↦ weaker code _ _ _ imp) _ _ _ seen

#print axioms loose
end Speedrun.Warps.Skid.PadMotion
