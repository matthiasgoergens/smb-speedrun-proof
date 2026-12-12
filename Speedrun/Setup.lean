import Speedrun.Selector

namespace Speedrun.Selector.Setup

def iteration (s : CPU) :=
  (s.store ((0x300+s.y.toNat)%65536) s.a).ldy (BitVec.ofNat 8 (s.y.toNat+1))

def loop (r : ROM) (fuel : Nat) (s : CPU) (test : RAM → Bool) :=
  run r (.before 0x907d) test fuel 0x9077 s

def start (s : CPU) := ((s.lda 0).store 0x774 0).ldy 0

structure Code (r : ROM) : Prop where
  enter : ∀ fuel s test,
    run r (.before 0x907d) test (fuel+3) 0x9071 s = loop r fuel (start s) test
  step : ∀ fuel s test,
    loop r (fuel+4) s test =
      let t := iteration s
      choose (inv t.zero) (loop r (fuel+1) t test) (test t.ram)

def cleared (m : RAM) (y : Nat) : RAM :=
  fun i => if 0x300+y ≤ i ∧ i < 0x400 then 0 else m i

private theorem loop_result {r : ROM} (code : Code r) (n : Nat) (s : CPU)
    (count : n + s.y.toNat = 255) (zero : s.a = 0) (test : RAM → Bool) :
    loop r (3*n+4) s test = test (cleared s.ram s.y.toNat) := by
  induction n generalizing s with
  | zero =>
    rw [show 3*0+4 = 0+4 by rfl,code.step]
    have done : (iteration s).zero = true := by
      simp [iteration,CPU.ldy,equal,show s.y.toNat = 255 by omega]
    simp only [choose,inv,done,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    congr 1
    funext i
    simp [cleared,iteration,CPU.ldy,CPU.store,zero,show s.y.toNat = 255 by omega]
    split <;> split <;> first | rfl | omega
  | succ n ih =>
    rw [show 3*(n+1)+4 = (3*n+3)+4 by omega,code.step]
    have y : (iteration s).y.toNat = s.y.toNat + 1 := by
      simp [iteration,CPU.ldy,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show s.y.toNat+1 < 256 by omega)]
    have more : (iteration s).zero = false := by
      simp [iteration,CPU.ldy,equal,← BitVec.toNat_inj,
        Nat.mod_eq_of_lt (show s.y.toNat+1 < 256 by omega)]
    simp only [choose,inv,more,Bool.not_false,↓reduceIte]
    rw [ih (iteration s) (by omega) zero, y]
    congr 1
    funext i
    simp only [cleared,iteration,CPU.ldy,CPU.store,zero,
      Nat.mod_eq_of_lt (show 0x300+s.y.toNat < 65536 by omega)]
    repeat' first | rfl | omega | split

theorem clear_page {r : ROM} (code : Code r) (s : CPU) (test : RAM → Bool) :
    run r (.before 0x907d) test 772 0x9071 s =
      test (cleared (start s).ram 0) := by
  rw [show 772 = 769+3 by rfl,code.enter]
  exact loop_result code 255 (start s) rfl rfl test

end Speedrun.Selector.Setup
