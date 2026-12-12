import Speedrun.Selector
import Speedrun.IntervalTimer

namespace Speedrun.Selector.DecTimers

def loop (r : ROM) (post : RAM → Bool) (fuel : Nat) (s : CPU) (x : Byte) :=
  execute r (.before 0x8119) (fun t => post t.ram) fuel 0x810e s x []

def index (x : Byte) := (0x780 + x.toNat) % 65536

def tailState (s : CPU) (x : Byte) :=
  {s with zero := equal (x-1) 0, negative := (x-1).msb}

/-- X is the highest timer index. Stop after the last BPL.
The zero case skips DEC and leaves one extra instruction of fuel. -/
structure Code (r : ROM) : Prop where
  entry : ∀ fuel s post,
    run r (.before 0x8119) post (fuel+6) 0x8100 s =
      let p := s.ram 0x77f - 1
      let t := {s.store 0x77f p with zero := equal p 0, negative := p.msb}
      choose (inv p.msb) (loop r post (fuel+3) t 20)
        (loop r post fuel {(t.lda 20).store 0x77f 20 with zero := equal 35 0, negative := (35 : Byte).msb} 35)
  step : ∀ fuel s (x : Byte) post, x.toNat ≤ 35 →
    loop r post (fuel+6) s x =
      let i := index x
      let b := s.ram i
      let t := tailState (s.lda b) x
      let go := fun (n : Nat) (u : CPU) =>
        choose (inv (x-1).msb) (loop r post (n+1) u (x-1)) (post u.ram)
      choose (equal b 0) (go (fuel+1) t)
        (if i < 0x800 then go fuel (t.store i (b-1)) else false)

def sample (s : CPU) : NES.IntervalTimer :=
  ⟨(s.ram 0x77f).toNat,(s.ram 0x7a0).toNat⟩

def update (s : CPU) (n : Nat) : NES.IntervalTimer :=
  ⟨(s.ram 0x77f).toNat, (s.ram 0x7a0).toNat - (if 32 ≤ n then 1 else 0)⟩

private theorem previous : ∀ x : Byte, x.toNat ≤ 35 →
    inv (x-1).msb = decide (0 < x.toNat) ∧ (0 < x.toNat → (x-1).toNat+1 = x.toNat) :=
  by decide +kernel

private theorem iter {r : ROM} (code : Code r) (post : NES.IntervalTimer → Bool)
    (s : CPU) (x : Byte) (n fuel : Nat) (eq : x.toNat = n) (small : n ≤ 35)
    (enough : 5*n+6 ≤ fuel) :
    loop r (fun m => post ⟨(m 0x77f).toNat,(m 0x7a0).toNat⟩) fuel s x =
      post (update s n) := by
  induction n generalizing s x fuel with
  | zero =>
    have hx : x = 0 := BitVec.eq_of_toNat_eq eq
    subst x
    rw [show fuel = (fuel-6)+6 by omega, code.step _ _ _ _ (by omega)]
    simp only [choose,show inv ((0 : Byte)-1).msb = false by decide +kernel,
      Bool.false_eq_true,↓reduceIte]
    split <;> rfl
  | succ n ih =>
    have ⟨branch,sub⟩ := previous x (by omega)
    rw [show fuel = (fuel-6)+6 by omega, code.step _ _ _ _ (by omega)]
    have idx : index x = 0x780+(n+1) := by
      unfold index
      rw [eq,Nat.mod_eq_of_lt (by omega)]
    have addr : index x < 0x800 := by omega
    have yes : inv (x-1).msb = true := by rw [branch]; simp [eq]
    have pred : (x-1).toNat = n := by have := sub (by omega); omega
    simp only [choose,yes,↓reduceIte,addr,equal,beq_iff_eq]
    split
    · next zero =>
        rw [ih _ _ _ pred (by omega) (by omega)]
        congr 1
        simp only [update,tailState,CPU.lda]
        by_cases k : n+1 = 32
        · rw [idx,k] at zero
          simp [zero]
        have same : (32 ≤ n) ↔ (32 ≤ n+1) := by omega
        simp only [same]
    · next nz =>
        rw [ih _ _ _ pred (by omega) (by omega)]
        congr 1
        simp only [update,tailState,CPU.lda,CPU.store,ite_eq_right (show 0x77f ≠ index x by omega)]
        by_cases k : n+1 = 32
        · have dec : ∀ b : Byte, b ≠ 0 → (b-1).toNat = b.toNat-1 := by decide +kernel
          rw [ite_eq_left (show 0x7a0 = index x by omega),dec _ nz,← show 0x7a0 = index x by omega]
          simp [show n = 31 by omega]
        have same : (32 ≤ n) ↔ (32 ≤ n+1) := by omega
        rw [ite_eq_right (show 0x7a0 ≠ index x by omega)]
        simp only [same]

theorem correct {r : ROM} (code : Code r) (s : CPU) (ok : (sample s).phase ≤ 20)
    (post : NES.IntervalTimer → Bool) :
    run r (.before 0x8119) (fun m => post ⟨(m 0x77f).toNat,(m 0x7a0).toNat⟩)
      187 0x8100 s = post ((sample s).tick 20) := by
  rw [show 187 = 181+6 by rfl,code.entry]
  obtain ⟨branch,sub⟩ := previous (s.ram 0x77f) (Nat.le_trans ok (by decide))
  simp only [choose,branch,decide_eq_true_eq]
  split
  · next pos =>
      rw [iter code post _ 20 20 _ rfl (by decide) (by decide)]
      have := sub pos
      simp [update,sample,NES.IntervalTimer.tick,CPU.store,Nat.ne_of_gt pos]
      congr 2 <;> omega
  · next zero =>
      rw [iter code post _ 35 35 _ rfl (by decide) (by decide)]
      simp [update,sample,NES.IntervalTimer.tick,CPU.store,CPU.lda,
        show (s.ram 0x77f).toNat = 0 by omega]

end Speedrun.Selector.DecTimers
#print axioms Speedrun.Selector.DecTimers.correct
