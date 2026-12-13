import Speedrun.CoastGravity

namespace Speedrun.Warps.Skid
open Selector NES

abbrev GravityTest := Byte → Byte → Byte → Byte → Bool

/-- Player path after the spring check. Includes the velocity clamp
and the return through the saved zero accumulator. -/
def gravityCall (rom : ROM) (s : CPU) (test : GravityTest) :=
  execute rom (.rtsX 0) (fun t ↦ test (t.ram 0xce) (t.ram 0x416)
    (t.ram 0x9f) (t.ram 0x433)) 50 0xbf59 s 0 []

def gravityResult (m : RAM) (test : GravityTest) :=
  let frac := arithmetic (m 0x416) (m 0x433) true false
  let force := arithmetic (m 0x433) (m 0x709) true false
  let speed := (arithmetic (m 0x9f) 0 true force.2).1
  let done := fun v f ↦ choose (equal 0 0) (test (yAdder m) frac.1 v f) false
  let free := done speed force.1
  choose (speed - 4).msb free (choose (inv (ge force.1 128)) free (done 4 0))

def PlayerGravity (rom : ROM) :=
  ∀ s test, gravityCall rom s test =
    choose (inv (s.ram 0x9f).msb) (gravityResult s.ram test) (gravityResult s.ram test)

def packedY (m : RAM) : Int := 256*(m 0xce).toNat + ((m 0x416).toNat : Int)

def Integrate (rom : ROM) (y v z w : Int) (g : Nat) :=
  ∃ s : CPU, packedY s.ram = y ∧ verticalSpeed s.ram = v ∧ (s.ram 0x709).toNat = g ∧
    gravityCall rom s (fun p f u r ↦ decide (256*p.toNat + (f.toNat : Int) = z ∧
      256*signedByte u.toFin + (r.toNat : Int) = w)) = true

private theorem high (u : Byte) (c : Bool)
    (lo : -5 ≤ signedByte u.toFin) (hi : signedByte u.toFin < 0) :
    let w := (arithmetic u 0 true c).1
    (w-4).msb = true ∧ signedByte w.toFin = signedByte u.toFin + (c.toNat : Int) := by
  revert u c
  decide +kernel

private theorem sumByte (a b : Byte) :
    let z := arithmetic a b true false
    (z.1.toNat : Int) + 256*z.2.toNat = (a.toNat : Int)+b.toNat := by
  simp only [arithmetic,↓reduceIte,BitVec.toNat_ofNat,Bool.toNat_false]
  have bit (t : Bool) : t.toNat = if t then 1 else 0 := by cases t <;> rfl
  simp only [bit,decide_eq_true_eq]
  split <;> omega

/-- No wrap or clamp on an ordinary rising step, including the
update which first makes velocity nonnegative. -/
theorem Integrate.rise (code : PlayerGravity rom) (step : Integrate rom y v z w g)
    (margin : 1280 ≤ y) (lo : -1280 ≤ v) (up : v < 0) :
    z = y+v ∧ w = v+g := by
  obtain ⟨s,rfl,rfl,rfl,seen⟩ := step
  unfold verticalSpeed at lo up
  obtain ⟨neg,speed⟩ := high (s.ram 0x9f)
    (arithmetic (s.ram 0x433) (s.ram 0x709) true false).2 (by omega) (by omega)
  rw [code] at seen
  simp only [choose,ite_self,gravityResult,neg,↓reduceIte,equal,beq_self_eq_true,
    decide_eq_true_eq] at seen
  obtain ⟨pos,vel⟩ := seen
  have force := sumByte (s.ram 0x433) (s.ram 0x709)
  have frac := sumByte (s.ram 0x416) (s.ram 0x433)
  have sign : (s.ram 0x9f).toNat = signedByte (s.ram 0x9f).toFin + 256 := by
    unfold signedByte at *
    simp only [BitVec.val_toFin] at *
    split at up <;> split <;> omega
  have pixel : (yAdder s.ram).toNat =
      ((s.ram 0x9f).toNat + (s.ram 0xce).toNat +
        (arithmetic (s.ram 0x416) (s.ram 0x433) true false).2.toNat) % 256 := by
    simp [yAdder,arithmetic]
  unfold packedY at margin ⊢
  unfold verticalSpeed
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.Integrate.rise
