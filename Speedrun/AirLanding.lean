import Speedrun.AirPair
import Speedrun.CoastGravity
import Speedrun.LaunchBlock

namespace Speedrun.Warps.Skid
open Selector NES

/-- Three checkpoints of the ordinary landing path. Ignore registers
across spring and down-pipe tests, retaining the height byte across
the first call. The spring path which changes height is excluded. -/
def SnapCode (rom : ROM) :=
  (∀ (s : CPU) (x : Byte), execute rom (.call 0xdd44 0xdec4) (fun _ ↦ true) 4 0xdd37 s x [] =
    choose (inv (ge (s.ram 4) 5)) true false) ∧
  (∀ (s : CPU) (x : Byte) (test : Byte → Bool),
    execute rom (.call 0xdd4d 0xdee8) (fun t ↦ test (t.ram 0xce)) 4 0xdd47 s x [] =
      test (mask 0xf0 (s.ram 0xce))) ∧
  ∀ (s : CPU) (x : Byte) (test : Byte → Bool),
    execute rom (.before 0xdd5e) (fun t ↦ test (t.ram 0x1d)) 8 0xdd50 s x [] = test 0

def Snapped (rom : ROM) (y base : Nat) (state : Byte) :=
  ∃ (s t u : CPU) (x : Byte), (s.ram 4).toNat = y%16 ∧ (t.ram 0xce).toNat = y ∧
    execute rom (.call 0xdd44 0xdec4) (fun _ ↦ true) 4 0xdd37 s x [] = true ∧
    execute rom (.call 0xdd4d 0xdee8) (fun q ↦ decide ((q.ram 0xce).toNat = base))
      4 0xdd47 t x [] = true ∧
    execute rom (.before 0xdd5e) (fun q ↦ q.ram 0x1d == state) 8 0xdd50 u x [] = true

theorem Snapped.result (snap : SnapCode rom) (land : Snapped rom y base state) :
    y%16 ≤ 4 ∧ base = y/16*16 ∧ state = 0 := by
  obtain ⟨s,t,u,x,off,atY,branch,height,mode⟩ := land
  rw [snap.1] at branch
  rw [snap.2.1 t x (fun z ↦ decide (z.toNat = base)),decide_eq_true_eq] at height
  rw [snap.2.2 u x (fun z ↦ z == state),beq_iff_eq] at mode
  have check : ∀ z : Byte, choose (inv (ge z 5)) true false = true → z.toNat ≤ 4 :=
    by decide +kernel
  have clear : ∀ z : Byte, (mask 0xf0 z).toNat = z.toNat / 16 * 16 := by decide +kernel
  rw [clear,atY] at height
  exact ⟨off ▸ check _ branch,height.symm,mode.symm⟩

/-- Link the next airborne selector entry to the jump gate, then
carry only Y, its fraction and vertical speed to integration. -/
def NextAir (rom : ROM) (base : Nat) (state : Byte) (y : Nat) :=
  ∃ (s : CPU) (out : RAM), s.ram 0x704 = 0 ∧ s.ram 0x1d = state ∧
    (∀ post, run rom (.before 0xb51c) post 80 0xb450 s = post out) ∧
    out 0x1d ≠ 0 ∧ VerticalMove rom base y (verticalSpeed out) (out 0x416).toNat

theorem NextAir.height (tree : JumpTree rom) (gravity : GravityCode rom)
    (next : NextAir rom base 0 y) (lo : 5 ≤ base) : y+4 = base ∨ y+5 = base := by
  obtain ⟨s,out,dry,ground,entry,air,move⟩ := next
  have free : s.ram 0x1d ≠ 3 := by rw [ground]; decide
  have taken : launch s.ram = true := by
    have test := gate_of_tree tree s.ram s.a s.y s.zero s.carry s.negative
      (fun state _ _ _ _ _ _ _ _ _ ↦ state == 0) dry free
    change run rom _ _ _ _ s = _ at test
    rw [entry] at test
    cases h : launch s.ram with
    | true => rfl
    | false =>
      simp [h,observe,ground] at test
      exact False.elim (air test)
  let test : LaunchTest := fun frac high low _ _ ↦
    decide (frac.toNat = 0 ∧ (256*signedByte high.toFin + (low.toNat : Int) = -1024 ∨
      256*signedByte high.toFin + (low.toNat : Int) = -1280))
  have init := launch_model tree s dry free taken test
  have ok : initBytes test (launchClass (s.ram 0x700)) = true := by
    cases launchClass (s.ram 0x700) <;> decide
  rw [entry,ok] at init
  have data : (out 0x416).toNat = 0 ∧ (verticalSpeed out = -1024 ∨ verticalSpeed out = -1280) :=
    of_decide_eq_true init
  rcases move with ⟨_,_⟩ | ⟨t,atY,speed,frac,seen⟩
  · omega
  rw [gravity t (fun z ↦ decide (z.toNat = y))] at seen
  simp only [choose,ite_self,decide_eq_true_eq] at seen
  have sign : ∀ b : Byte, signedByte b.toFin = b.toNat ∨
      signedByte b.toFin = (b.toNat : Int)-256 := by decide +kernel
  have := sign (t.ram 0x9f)
  have bit (b : Bool) : b.toNat = if b then 1 else 0 := by cases b <;> rfl
  simp only [yAdder,arithmetic,↓reduceIte,BitVec.toNat_ofNat,bit,
    decide_eq_true_eq,Bool.false_eq_true] at seen
  unfold verticalSpeed at *
  repeat' split at seen <;> omega

/-- Even jumping on the next update cannot give two consecutive
airborne landings. No restrictions on the second jump's speed class. -/
theorem noDoubleLanding (snap : SnapCode rom) (tree : JumpTree rom)
    (gravity : GravityCode rom) (first : Snapped rom y base state) (low : 16 ≤ y)
    (next : NextAir rom base state z) (second : Snapped rom z nextBase nextState) : False := by
  obtain ⟨_,eq,rfl⟩ := first.result snap
  have := next.height tree gravity (by omega)
  have := (second.result snap).1
  omega

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.noDoubleLanding
