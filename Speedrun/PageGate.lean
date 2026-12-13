import Speedrun.PlayerGravity
import Speedrun.HighProbes
import Speedrun.FirstWrap

namespace Speedrun.Warps.Skid.PageGate
open Selector NES

def pageCall (rom : ROM) (s : CPU) (test : Byte → Bool) :=
  execute rom (.rtsX 0) (fun t ↦ test (t.ram 0xb5)) 50 0xbf59 s 0 []

def pageAfter (m : RAM) (sign : Byte) :=
  let frac := arithmetic (m 0x416) (m 0x433) true false
  let pixel := arithmetic (m 0x9f) (m 0xce) true frac.2
  (arithmetic (m 0xb5) sign true pixel.2).1

def gate (rom : ROM) (s : CPU) :=
  run rom (.before 0xdc8c) (fun _ ↦ true) 5 0xdc86 s

structure Code (rom : ROM) : Prop where
  page : ∀ s test, pageCall rom s test =
    choose (inv (s.ram 0x9f).msb)
      (gravityResult s.ram (fun _ _ _ _ ↦ test (pageAfter s.ram 0)))
      (gravityResult s.ram (fun _ _ _ _ ↦ test (pageAfter s.ram 255)))
  guard : ∀ s, gate rom s = choose (inv (equal (s.ram 0xb5) 1)) false true

/-- Pass the page returned by gravity to the collision gate. No other
register or RAM cell must agree between the two calls. -/
def Pass (rom : ROM) (y v : Int) :=
  ∃ s t : CPU, packedY s.ram = y ∧ verticalSpeed s.ram = v ∧
    s.ram 0xb5 ≠ 0 ∧ pageCall rom s (fun p ↦ p == t.ram 0xb5) = true ∧ gate rom t = true

theorem Pass.within (code : Code rom) (pass : Pass rom y v) (down : 0 ≤ v) :
    y + v < 65536 := by
  obtain ⟨s,t,rfl,rfl,page,call,guard⟩ := pass
  have sign (u : Byte) : 0 ≤ signedByte u.toFin → u.msb = false ∧
      (u.toNat : Int) = signedByte u.toFin := by
    revert u
    decide +kernel
  unfold verticalSpeed at down ⊢
  obtain ⟨clear,velocity⟩ := sign (s.ram 0x9f) (by omega)
  rw [code.guard] at guard
  simp [choose,inv,equal] at guard
  rw [code.page] at call
  simp [clear,inv,choose,gravityResult,equal,guard] at call
  have carry (u : Byte) (c : Bool) (nonzero : u ≠ 0)
      (eq : (arithmetic u 0 true c).1 = 1) : c = false := by
    revert u c
    decide +kernel
  unfold pageAfter at call
  have noCarry := carry _ _ page call
  have bit (t : Bool) : t.toNat = if t then 1 else 0 := by cases t <;> rfl
  simp only [arithmetic,↓reduceIte,bit,decide_eq_true_eq,decide_eq_false_iff_not] at noCarry
  unfold packedY
  repeat' split at noCarry
  all_goals omega

#print axioms Pass.within

/-- The two observations of gravity start in the same CPU state.
The caller links the four returned vertical bytes to the next probe
and the returned page to the collision check. -/
def Step (rom : ROM) (y v z w : Int) (g : Nat) :=
  ∃ s t : CPU, packedY s.ram = y ∧ verticalSpeed s.ram = v ∧
    (s.ram 0x709).toNat = g ∧
    gravityCall rom s (fun p f u r ↦ decide (256*p.toNat + (f.toNat : Int) = z ∧
      256*signedByte u.toFin + (r.toNat : Int) = w)) = true ∧
    s.ram 0xb5 ≠ 0 ∧ pageCall rom s (fun p ↦ p == t.ram 0xb5) = true ∧ gate rom t = true

theorem Step.descend (code : Code rom) (gravity : PlayerGravity rom)
    (step : Step rom y v z w g) (down : 0 ≤ v) (after : 0 ≤ w) :
    z = y+v ∧ w = (if 1024 ≤ v+g ∧ 128 ≤ (v+g)%256 then 1024 else v+g) := by
  obtain ⟨s,t,py,speed,rate,call,rest⟩ := step
  have update : Integrate rom y v z w g := ⟨s,py,speed,rate,call⟩
  have pass : Pass rom y v := ⟨s,t,py,speed,rest⟩
  exact update.descendWithin gravity (pass.within code down) down (.inr after)

/-- The ordinary projection already prevents wrap at speeds below
32 pixels. Only later fast steps need the extra page observation. -/
def Extra (rom : ROM) (y v : Nat → Int) (g : Nat → Nat) :=
  Code rom ∧ ∀ k < 9, 8192 ≤ v k →
    (k = 0 ∧ Integrate rom (y k) (v k) (y (k+1)) (v (k+1)) (g k)) ∨
    Step rom (y k) (v k) (y (k+1)) (v (k+1)) (g k)

theorem upper (gravity : PlayerGravity rom) {y v : Nat → Int} {g : Nat → Nat}
    (band : ∀ k < 10, y k < 207*256 ∧ 0 ≤ v k ∧ 1280 ≤ y k%4096)
    (rates : ∀ k < 9, Heights.Rate (g k))
    (calls : ∀ k < 9, 0 ≤ v k → 1280 ≤ y k%4096 → v k < 8192 →
      Integrate rom (y k) (v k) (y (k+1)) (v (k+1)) (g k))
    (extra : Extra rom y v g) : y 0 ≤ 35348 := by
  have inside (k : Nat) (h : k ≤ 9) : y k < 207*256 ∧ 1280 ≤ y k%4096 :=
    ⟨(band k (by omega)).1,(band k (by omega)).2.2⟩
  have down (k : Nat) (h : k ≤ 9) := (band k (by omega)).2.1
  have link (k : Nat) (h : k < 9) :
      Integrate rom (y k) (v k) (y (k+1)) (v (k+1)) (g k) ∧
      (k = 0 ∨ y k + v k < 65536) := by
    obtain ⟨hi,d,offset⟩ := band k (by omega)
    by_cases slow : v k < 8192
    · exact ⟨calls k h d offset slow,.inr (by omega)⟩
    rcases extra.2 k h (by omega) with ⟨first,call⟩ | ⟨s,t,py,speed,rate,call,rest⟩
    · exact ⟨call,.inl first⟩
    have pass : Pass rom (y k) (v k) := ⟨s,t,py,speed,rest⟩
    exact ⟨⟨s,py,speed,rate,call⟩,.inr (pass.within extra.1 d)⟩
  have velocity (k : Nat) (h : k < 9) :
      (v (k+1)).toNat = Heights.clamp ((v k).toNat + g k) := by
    have d := down k (by omega)
    have speed := (link k h).1.afterWrap gravity d (down _ (by omega))
    unfold Heights.clamp
    split at speed <;> split <;> omega
  have next (k : Nat) (h : k < 9) (safe : y k + v k < 65536) :
      Heights.Rate (g k) ∧ y (k+1) = y k + v k ∧
      (v (k+1)).toNat = Heights.clamp ((v k).toNat + g k) :=
    ⟨rates k h,((link k h).1.descendWithin gravity safe (down k (by omega))
      (.inr (down _ (by omega)))).1,velocity k h⟩
  have first : y 0 + v 0 < 65536 := by
    apply Int.lt_of_not_ge
    intro wrap
    have pos : 0 ≤ y 1 := by
      obtain ⟨s,py,_⟩ := (link 1 (by decide)).1
      unfold packedY at py
      omega
    exact Heights.firstWrap inside pos wrap (velocity 0 (by decide))
      (fun k lo h ↦ next k h (by have := (link k h).2; omega))
  have moves (k : Nat) (h : k < 9) :=
    next k h (by rcases (link k h).2 with rfl | safe; exact first; exact safe)
  by_cases cap : v 0 ≤ 4095
  · exact Heights.upper inside down cap moves
  exact Int.le_of_not_gt fun high ↦ Heights.highBlocked inside down high (by omega) moves

#print axioms Step.descend
#print axioms upper
end Speedrun.Warps.Skid.PageGate
