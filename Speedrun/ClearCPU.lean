import Speedrun.RoomClear

namespace Speedrun.Warps.RoomClear
open Speedrun.Selector
unseal choose inv equal ge

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

variable {r : ROM} (code : loop r = true) (post : CPU → Bool)

private abbrev go (r : ROM) (post : CPU → Bool) (fuel pc : Nat) (s : CPU) (x : Byte) :=
  execute r (.rtsX 255) post fuel pc s x []

include code

-- Each projection below selects an opcode and its operand from loop.
-- The interpreter computes branch targets from the signed offsets.
private theorem store (f : Nat) (s : CPU) (x : Byte)
    (addr : ((s.ram 6).toNat + 256*(s.ram 7).toNat + s.y.toNat)%65536 < 2048) :
    go r post (f+1) 0x90dc s x =
      go r post f 0x90de (s.store
        (((s.ram 6).toNat + 256*(s.ram 7).toNat + s.y.toNat)%65536) s.a) x := by
  simp only [loop,Bool.and_eq_true,beq_iff_eq] at code
  have op : r 0x90dc = 0x91 ∧ r (0x90dc+1) = 6 := code.1.1.1.1.1.1.2
  unfold go
  rw [execute,op.1,op.2]
  change (if ((s.ram 6).toNat + 256*(s.ram 7).toNat + s.y.toNat)%65536 < 2048 then _ else _) = _
  rw [ite_eq_left addr]

private def state (m : RAM) (y : Nat) (z c n : Bool) : CPU :=
  ⟨m,0,BitVec.ofNat 8 y,z,c,n⟩

private theorem decY (f : Nat) (m : RAM) (y : Nat) (hy : y < 256) (x : Byte) (z c n : Bool) :
    go r post (f+3) 0x90de (state m y z c n) x =
    let v := BitVec.ofNat 8 (y+255)
    go r post f (if v = 255 then 0x90e3 else 0x90d4)
      (state m (y+255) (equal v 255) (ge v 255) (v - 255).msb) x := by
  simp only [loop,Bool.and_eq_true,beq_iff_eq] at code
  have dey := code.1.1.1.1.1.2
  have cmp := code.1.1.1.1.2
  have bne := code.1.1.1.2
  unfold go
  rw [execute,ite_eq_right (by decide),dey]
  dsimp only [Nat.reduceAdd]
  change execute r _ _ (f+2) 0x90df _ _ _ = _
  rw [execute,ite_eq_right (by decide),cmp.1,cmp.2]
  change execute r _ _ (f+1) 0x90e1 _ _ _ = _
  rw [execute,ite_eq_right (by decide),bne.1,bne.2]
  change choose (inv (equal (BitVec.ofNat 8 ((BitVec.ofNat 8 y).toNat+255)) 255)) _ _ = _
  have yy : (BitVec.ofNat 8 y).toNat = y := Nat.mod_eq_of_lt hy
  dsimp only [state,CPU.ldy]
  rw [yy]
  by_cases h : BitVec.ofNat 8 (y+255) = 255
  · rw [ite_eq_left h,h]
    rfl
  · have yes : inv (equal (BitVec.ofNat 8 (y+255)) 255) = true := by simp [inv,equal]; exact h
    rw [ite_eq_right h,yes]
    rfl

-- Page 1 executes CPY and BCS and omits STA in the protected region.
private def extra (x y : Nat) := if x = 1 then if y < 96 then 2 else 1 else 0

private theorem writeY (f : Nat) (m : RAM) (x y : Nat) (z c n : Bool)
    (hx : x < 8) (hy : y < 256) (lo : m 6 = 0) (hi : (m 7).toNat = x) :
    ∃ a b d, go r post (f+3+extra x y) 0x90d4 (state m y z c n) (BitVec.ofNat 8 x) =
      go r post f 0x90de (state (step x y m) y a b d) (BitVec.ofNat 8 x) := by
  have yy : (BitVec.ofNat 8 y).toNat = y := Nat.mod_eq_of_lt hy
  have xx : (BitVec.ofNat 8 x).toNat = x := Nat.mod_eq_of_lt (by omega)
  have write (a b d : Bool) :
      go r post (f+1) 0x90dc (state m y a b d) (BitVec.ofNat 8 x) =
      go r post f 0x90de
        (state (put m (((m 6).toNat + 256*(m 7).toNat + y)%65536) 0) y a b d)
        (BitVec.ofNat 8 x) := by
    rw [store code]
    · dsimp only [state,CPU.store]
      rw [yy]
      rfl
    · dsimp only [state]
      rw [yy,hi,lo]
      rw [show (0 : Byte).toNat = 0 from rfl]
      omega
  simp only [loop,Bool.and_eq_true,beq_iff_eq] at code
  have cpx := code.1.1.1.1.1.1.1.1.1.1.2
  have bne := code.1.1.1.1.1.1.1.1.1.2
  have cpy := code.1.1.1.1.1.1.1.1.2
  have bcs := code.1.1.1.1.1.1.1.2
  let a := if x = 1 then BitVec.ofNat 8 y else BitVec.ofNat 8 x
  let b : Byte := if x = 1 then 96 else 1
  refine ⟨equal a b,ge a b,(a-b).msb,?_⟩
  rw [Nat.add_right_comm f 3]
  unfold go
  rw [execute,ite_eq_right (by decide),cpx.1,cpx.2]
  change execute r _ _ (f+extra x y+2) 0x90d6 _ _ _ = _

  rw [execute,ite_eq_right (by decide),bne.1,bne.2]
  change choose (inv (equal (BitVec.ofNat 8 x) 1)) _ _ = _
  by_cases h : x = 1
  · subst h
    rw [show inv (equal (BitVec.ofNat 8 1) 1) = false from rfl,
      show ∀ t e, choose false t e = e from fun _ _ => rfl]
    change execute r _ _ (f+extra 1 y+1) 0x90d8 _ _ _ = _
    rw [execute,ite_eq_right (by decide),cpy.1,cpy.2]
    by_cases less : y < 96
    · simp only [extra,ite_eq_left less,ite_true,step,Nat.not_le.mpr less,and_false,ite_false]
      change execute r _ _ (f+2) 0x90da _ _ _ = _
      rw [execute,ite_eq_right (by decide),bcs.1,bcs.2]
      change choose (ge (BitVec.ofNat 8 y) 96) _ _ = _
      have miss : ge (BitVec.ofNat 8 y) 96 = false := by
        simp [ge,BitVec.le_def,Nat.mod_eq_of_lt hy,less]
      rw [miss]
      exact write _ _ _
    · simp only [extra,ite_eq_right less,ite_true,step,Nat.le_of_not_gt less,and_self]
      change execute r _ _ (f+1) 0x90da _ _ _ = _
      rw [execute,ite_eq_right (by decide),bcs.1,bcs.2]
      change choose (ge (BitVec.ofNat 8 y) 96) _ _ = _
      have hit : ge (BitVec.ofNat 8 y) 96 = true := by
        simp [ge,BitVec.le_def,Nat.mod_eq_of_lt hy,Nat.le_of_not_gt less]
      rw [hit]
      rfl
  · have yes : inv (equal (BitVec.ofNat 8 x) 1) = true := by
      simp [inv,equal]
      intro eq
      have := congrArg BitVec.toNat eq
      rw [xx] at this
      exact h this
    rw [yes]
    simp only [extra,h,ite_false,step,false_and,a,b]
    exact write _ _ _

-- Six instructions per byte before the page 1 adjustment.
private def cost (x k : Nat) := 6*k + if x = 1 then k + min k 96 else 0

private theorem runSweep (f : Nat) (x y : Nat) (hx : x < 8) (hy : y < 256)
    (m : RAM) (z c n : Bool) (lo : m 6 = 0) (hi : (m 7).toNat = x) :
    go r post (f + cost x (y+1)) 0x90d4 (state m y z c n) (BitVec.ofNat 8 x) =
    go r post f 0x90e3 (state (sweep x (y+1) m) 255 true true false) (BitVec.ofNat 8 x) := by
  induction y generalizing m z c n with
  | zero =>
    have eq : f + cost x 1 = f+3+3+extra x 0 := by
      unfold cost extra
      split <;> simp <;> omega
    obtain ⟨a,b,d,h⟩ := writeY code post (f+3) m x 0 z c n hx hy lo hi
    rw [eq,h,decY code post f _ _ hy]
    rfl
  | succ y ih =>
    have eq : f + cost x (y+1+1) = f+cost x (y+1)+3+3+extra x (y+1) := by
      unfold cost extra
      split
      · split <;> omega
      · omega
    obtain ⟨a,b,d,h⟩ := writeY code post (f+cost x (y+1)+3) m x (y+1) z c n hx hy lo hi
    rw [eq,h,decY code post _ _ _ hy]
    have dec : BitVec.ofNat 8 (y+1+255) = BitVec.ofNat 8 y := by
      apply BitVec.eq_of_toNat_eq
      simp
      omega
    have next : BitVec.ofNat 8 y ≠ 255 := by
      intro e
      have := congrArg BitVec.toNat e
      simp at this
      omega
    have small : 256*x+(y+1) < 65536 := by omega
    have st : step x (y+1) m =
        if x = 1 ∧ 96 ≤ y+1 then m else put m (256*x+(y+1)) 0 := by
      simp [step,lo,hi,Nat.mod_eq_of_lt small]
    have low : step x (y+1) m 6 = 0 := by rw [st]; grind [put]
    have high : (step x (y+1) m 7).toNat = x := by
      rw [st]
      split
      · exact hi
      · unfold put
        split
        · simp
          omega
        · exact hi
    dsimp only
    rw [dec,ite_eq_right next]
    rw [sweep]
    unfold state
    rw [dec]
    exact ih (by omega) _ _ _ _ low high

-- Each page adds STX before the sweep, followed by DEX and BPL.
private def ticks : Nat → Nat → Nat
  | 0, _ => 0
  | x+1, k => ticks x 256 + 2 + cost x k + 1

private theorem nextPage (f : Nat) (m : RAM) (x : Nat) (hx : x < 8) :
    go r post (f+2) 0x90e3 (state m 255 true true false) (BitVec.ofNat 8 x) =
      let v := BitVec.ofNat 8 x - 1
      go r post f (if x = 0 then 0x90e6 else 0x90d2)
        (state m 255 (equal v 0) true v.msb) v := by
  simp only [loop,Bool.and_eq_true,beq_iff_eq] at code
  have dex := code.1.1.2
  have bpl := code.1.2
  unfold go
  rw [execute,ite_eq_right (by decide),dex]
  change execute r _ _ (f+1) 0x90e4 _ _ _ = _
  rw [execute,ite_eq_right (by decide),bpl.1,bpl.2]
  change choose (inv (BitVec.ofNat 8 x - 1).msb) _ _ = _
  have cases : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ x = 6 ∨ x = 7 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl

private theorem startPage (f : Nat) (s : CPU) (x : Byte) :
    go r post (f+1) 0x90d2 s x = go r post f 0x90d4 (s.store 7 x) x := by
  simp only [loop,Bool.and_eq_true,beq_iff_eq] at code
  have stx := code.1.1.1.1.1.1.1.1.1.1.1.2
  unfold go
  rw [execute,stx.1,stx.2]
  rfl

private theorem runPage (f x y : Nat) (hx : x < 8) (hy : y < 256)
    (m : RAM) (z c n : Bool) (lo : m 6 = 0) :
    go r post (f+2+cost x (y+1)+1) 0x90d2 (state m y z c n) (BitVec.ofNat 8 x) =
    let v := BitVec.ofNat 8 x - 1
    let m' := sweep x (y+1) (put m 7 (BitVec.ofNat 8 x))
    go r post f (if x = 0 then 0x90e6 else 0x90d2) (state m' 255 (equal v 0) true v.msb) v := by
  rw [startPage code]
  change go r post _ _ (state (put m 7 (BitVec.ofNat 8 x)) y z c n) _ = _
  rw [runSweep code post (f+2) x y hx hy, nextPage code post f _ x hx]
  · simp [put,lo]
  · simp [put,Nat.mod_eq_of_lt (show x < 256 by omega)]

private theorem runPages (f x y : Nat) (hx : x < 8) (hy : y < 256)
    (m : RAM) (z c n : Bool) (lo : m 6 = 0) :
    go r post (f + ticks (x+1) (y+1)) 0x90d2 (state m y z c n) (BitVec.ofNat 8 x) =
    go r post f 0x90e6 (state (pages (x+1) (y+1) m) 255 false true true) 255 := by
  induction x generalizing y m z c n with
  | zero =>
    rw [ticks,ticks,← Nat.add_assoc,← Nat.add_assoc,runPage code post _ 0 y hx hy m z c n lo]
    rfl
  | succ x ih =>
    rw [ticks,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc,
      runPage code post _ (x+1) y hx hy m z c n lo,pages]
    dsimp only
    rw [ite_eq_right (Nat.succ_ne_zero x)]
    have sub : BitVec.ofNat 8 (x+1) - 1 = BitVec.ofNat 8 x := by
      rw [BitVec.ofNat_add]
      exact (show ∀ v : Byte, v + 1 - 1 = v by decide) _
    rw [sub]
    apply ih 255 (by omega) (by decide)
    rw [sweep_eq _ _ _ hx hy]
    · simp [block,put,lo]
    · simp [put,lo]
    · simp [put,Nat.mod_eq_of_lt (show x+1 < 256 by omega)]

private theorem beginClear (f : Nat) (s : CPU) (x : Byte) (j : Nat) (y : s.y = BitVec.ofNat 8 j) :
    go r post (f+3) 0x90cc s x =
    go r post f 0x90d2 (state (put s.ram 6 0) j true s.carry false) 7 := by
  simp only [loop,Bool.and_eq_true,beq_iff_eq] at code
  have first := code.1.1.1.1.1.1.1.1.1.1.1.1
  obtain ⟨⟨ldx,lda⟩,sta⟩ := first
  unfold go
  rw [execute,ite_eq_right (by decide),ldx.1,ldx.2]
  change execute r _ _ (f+2) 0x90ce _ _ _ = _
  rw [execute,ite_eq_right (by decide),lda.1,lda.2]
  change execute r _ _ (f+1) 0x90d0 _ _ _ = _
  rw [execute,ite_eq_right (by decide),sta.1,sta.2]
  cases s
  simp only at y
  subst y
  rfl

def count (y : Byte) := 1 + ticks 8 (y.toNat+1) + 3

/-- Execute the clear with any incoming Y. This includes the cold
start, title reset and a room change. -/
theorem arbitraryY (s : CPU) (x : Byte) :
    execute r (.rtsX 255) post (count s.y) 0x90cc s x [] =
      post ⟨pages 8 (s.y.toNat+1) (put s.ram 6 0),0,255,false,true,true⟩ := by
  have start := beginClear code post (1 + ticks 8 (s.y.toNat+1)) s x s.y.toNat (by simp)
  have finish := runPages code post 1 7 s.y.toNat (by decide) s.y.isLt
    (put s.ram 6 0) true s.carry false rfl
  refine (start.trans finish).trans ?_
  simp only [loop,Bool.and_eq_true,beq_iff_eq] at code
  unfold go
  rw [execute,code.2]
  rfl

omit code in
/-- Even if the first page is only partly cleared, pages five and
six are full sweeps. This covers both banks of the block buffer. -/
theorem buffer (m : RAM) (y : Byte) (j : Nat) (lo : 0x500 ≤ j) (hi : j < 0x6a0) :
    pages 8 (y.toNat+1) (put m 6 0) j = 0 := by
  rw [fast_eq _ _ _ (by decide) y.isLt (by rfl)]
  simp only [fast,block,put]
  grind

theorem bufferExit (s : CPU) (x : Byte) (j : Nat) (lo : 0x500 ≤ j) (hi : j < 0x6a0) :
    execute r (.rtsX 255) (fun u => u.ram j == 0) (count s.y) 0x90cc s x [] = true := by
  rw [arbitraryY code]
  exact beq_iff_eq.mpr (buffer s.ram s.y j lo hi)

#print axioms bufferExit

omit code in
theorem pageSeven (m : RAM) (y : Byte) (j : Nat) (high : 0x700 ≤ j) :
    pages 8 (y.toNat+1) (put m 6 0) j =
      if j ≤ 0x700+y.toNat then 0 else m j := by
  rw [fast_eq _ _ _ (by decide) y.isLt (by rfl)]
  simp only [fast,block,put]
  grind

/-- The modelled register and memory result just before the return.
X is checked separately by the interpreter's rtsX exit. -/
def result (m : RAM) : CPU := ⟨clear m,0,255,false,true,true⟩

/-- Run every instruction up to the RTS with arbitrary residual fuel. -/
theorem atReturn (f : Nat) (s : CPU) (x : Byte) (y : s.y = 75) :
    execute r (.rtsX 255) post (f+11587) 0x90cc s x [] =
      execute r (.rtsX 255) post f 0x90e6 (result s.ram) 255 [] := by
  have start := beginClear code post (f + ticks 8 76) s x 75 y
  have finish := runPages code post f 7 75 (by decide) (by decide)
    (put s.ram 6 0) true s.carry false rfl
  exact start.trans finish

theorem runClear (s : CPU) (x : Byte) (y : s.y = 75) :
    execute r (.rtsX 255) post 11588 0x90cc s x [] = post (result s.ram) := by
  refine (atReturn code post 1 s x y).trans ?_
  simp only [loop,Bool.and_eq_true,beq_iff_eq] at code
  rw [execute,code.2]
  rfl

theorem tooShort (s : CPU) (x : Byte) (y : s.y = 75) :
    execute r (.rtsX 255) post 11587 0x90cc s x [] = false := by
  exact (atReturn code post 0 s x y).trans rfl

#print axioms runClear
#print axioms tooShort

end Speedrun.Warps.RoomClear
