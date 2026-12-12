import Speedrun.EnemyHead

namespace Speedrun.Warps.EnemyHead
open Selector

/-- None forgets a register or flag. -/
def Has (a : Option α) (b : α) := a = none ∨ a = some b

private theorem Has.map {a : Option α} {b : α} (h : Has a b) (f : α → β) : Has (a.map f) (f b) := by
  rcases h with rfl|rfl <;> simp [Has]

structure Fits (s : State) (c : CPU) : Prop where
  y : Has s.y c.y.toNat
  a : Has s.a c.a.toNat
  z : Has s.zero c.zero
  k : Has s.carry c.carry

def pointer (m : RAM) := (m 0xe9).toNat + 256*(m 0xea).toNat

/-- All changes must be confined to the scratch, coordinates,
page state and transfer destination. -/
def mutableCell (j : Nat) : Prop :=
  j = 6 ∨ j = 7 ∨ (110 ≤ j ∧ j ≤ 115) ∨ (135 ≤ j ∧ j ≤ 140) ∨
    (182 ≤ j ∧ j ≤ 187) ∨ (207 ≤ j ∧ j ≤ 212) ∨
    j = 0x73a ∨ j = 0x73b ∨ j = 0x750 ∨ j = 0x751

def Keeps (m n : RAM) := ∀ j, ¬ mutableCell j → m j = n j

private theorem same (m : RAM) : Keeps m m := fun _ _ => rfl

private theorem store (c : CPU) (b : Byte) (ok : mutableCell j) :
    Keeps c.ram (c.store j b).ram := by
  intro a h
  simp [CPU.store,show a ≠ j by rintro rfl; contradiction]

private theorem byteEq (a b : Byte) : (a.toNat == b.toNat) = equal a b := by
  unfold equal
  exact Bool.eq_iff_iff.mpr (by simp only [beq_iff_eq,BitVec.toNat_inj])

private theorem lda (h : Fits s c) (eq : Has value (b : Byte).toNat) (pc : Nat) :
    Fits ({s with pc}.lda value) (c.lda b) := by
  refine ⟨h.y,eq,?_,h.k⟩
  have h' := eq.map (· == 0)
  rw [show (b.toNat == 0) = equal b 0 from byteEq b 0] at h'
  exact h'

private theorem ldy (h : Fits s c) (eq : Has value (b : Byte).toNat) (pc : Nat) :
    Fits ({s with pc}.ldy value) (c.ldy b) := by
  refine ⟨eq,h.a,?_,h.k⟩
  have h' := eq.map (· == 0)
  rw [show (b.toNat == 0) = equal b 0 from byteEq b 0] at h'
  exact h'

def Next (r : ROM) (x : Byte) (s : State) (c : CPU) (t : State) (d : CPU) :=
  ∀ (last : Nat), last ≠ s.pc → ∀ post fuel,
    execute r (.before last) post (fuel+1) s.pc c x [] =
    execute r (.before last) post fuel t.pc d x []

private def Sim (r : ROM) (x : Byte) (s : State) (c : CPU) (xs : List State) :=
  ∃ t ∈ xs, ∃ d, Fits t d ∧ Keeps c.ram d.ram ∧ Next r x s c t d

private theorem singleStep (d : CPU) (fit : Fits t d) (keep : Keeps c.ram d.ram)
    (eq : Next r x s c t d) : Sim r x s c [t] :=
  ⟨t,by simp,d,fit,keep,eq⟩

private theorem branchStep {taken : Bool} (fit : Fits s c) (lo : 0xc144 ≤ s.pc) (hi : s.pc < 0xc25e)
    (bound : b < 256) (h : Has take taken)
    (code : ∀ last, last ≠ s.pc → ∀ post fuel,
      execute r (.before last) post (fuel+1) s.pc c x [] =
        choose taken
          (execute r (.before last) post fuel
            (if b < 128 then s.pc+2+b else s.pc+2+b-256) c x [])
          (execute r (.before last) post fuel (s.pc+2) c x [])) :
    Sim r x s c (branch s b take) := by
  let pc := if taken then (if b < 128 then s.pc+2+b else s.pc+2+b-256) else s.pc+2
  have target : (s.pc+2+b+(if b < 128 then 0 else 65280))%65536 =
      (if b < 128 then s.pc+2+b else s.pc+2+b-256) := by split <;> omega
  refine ⟨{s with pc},?_,c,⟨fit.y,fit.a,fit.z,fit.k⟩,same _,?_⟩
  · rcases h with rfl|rfl <;> cases taken <;> simp [branch,pc,target]
  intro last ne post fuel
  rw [code last ne]
  cases taken <;> simp [pc,choose]

set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

local macro "fetch " run:ident op:ident : tactic =>
  `(tactic| (intro last ne post fuel
             rw [execute,ite_eq_right ($run last ne),($op)]
             rfl))

/-- For each instruction of the abstract parser, the concrete CPU
chooses a listed successor. Memory outside mutableCell is unchanged.
The operand checks in step exclude address wrap for branches. -/
private theorem simulate (fit : Fits s c) (slot : (x : Byte).toNat < 6)
    (ptrEq : pointer c.ram = ptr) (cur : (c.ram 0x739).toNat = i)
    (nonempty : (step r ptr i s).isEmpty = false) :
    Sim r x s c (step r ptr i s) := by
  unfold step at nonempty ⊢
  split at nonempty
  case isFalse => contradiction
  rename_i bounds
  rw [ite_eq_left bounds]
  obtain ⟨lo,hi,small⟩ := bounds
  let b := r (s.pc+1)
  let addr := b + 256*r (s.pc+2)
  let imm := BitVec.ofNat 8 b
  have num : imm.toNat = b := Nat.mod_eq_of_lt small
  have run : ∀ last, last ≠ s.pc → Exit.before last ≠ Exit.before s.pc :=
    fun _ ne eq => ne (by injection eq)
  unfold stepCore at nonempty ⊢
  split at nonempty <;> rename_i op
  case h_29 => contradiction
  · refine singleStep (c.ldy (c.ram addr)) (ldy fit ?_ _) (same _) ?_
    · change Has (if addr == 0x739 then some i else none) _
      split
      · rename_i h
        rw [eq_of_beq h,cur]
        exact .inr rfl
      exact .inl rfl
    fetch run op
  · split at nonempty
    · contradiction
    rename_i y hy
    dsimp only at nonempty ⊢
    split at nonempty
    case isFalse => contradiction
    rename_i ok
    rw [ite_eq_left ok]
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at ok
    have iy : c.y.toNat = y := by
      have h := fit.y
      simp [Has,hy] at h
      exact h.symm
    refine singleStep (c.lda (BitVec.ofNat 8 (r (ptr+y)))) (lda fit ?_ _) (same _) ?_
    · exact .inr (congrArg some (Nat.mod_eq_of_lt ok.2).symm)
    intro last ne post fuel
    rw [execute,ite_eq_right (run last ne),op]
    change (if ((c.ram (r (s.pc+1))).toNat + 256*(c.ram ((r (s.pc+1)+1)%256)).toNat + c.y.toNat)%65536 ≥ 0x8000 then _ else _) = _
    have ptr' : (c.ram 0xe9).toNat + 256 * (c.ram 0xea).toNat = ptr := ptrEq
    simp only [ok.1.1.1,iy,ptr',Nat.mod_eq_of_lt ok.1.2,ite_eq_left (show ptr+y ≥ 0x8000 by omega)]
    rfl
  · refine singleStep (c.lda imm) (lda fit (.inr (congrArg some num.symm)) _) (same _) ?_
    fetch run op
  · refine singleStep (c.lda (c.ram b)) (lda fit (.inl rfl) _) (same _) ?_
    fetch run op
  · refine singleStep (c.lda (c.ram ((b+x.toNat)%256))) (lda fit (.inl rfl) _) (same _) ?_
    fetch run op
  · refine singleStep (c.lda (c.ram addr)) (lda fit (.inl rfl) _) (same _) ?_
    fetch run op
  · refine singleStep (c.ldy (BitVec.ofNat 8 (c.y.toNat+1)))
      (ldy fit (fit.y.map fun y => (y+1)%256) _) (same _) ?_
    fetch run op
  · refine singleStep (c.ldy (BitVec.ofNat 8 (c.y.toNat+255)))
      (ldy fit (fit.y.map fun y => (y+255)%256) _) (same _) ?_
    fetch run op
  · refine singleStep (c.cmp imm) ⟨fit.y,fit.a,?_,?_⟩ (same _) ?_
    · have h := fit.a.map (· == b)
      rw [← num,byteEq] at h
      rw [num] at h
      exact h
    · have h := fit.a.map (fun a => decide (a ≥ b))
      rw [show decide (c.a.toNat ≥ b) = ge c.a imm by simp [ge,BitVec.le_def,num]] at h
      exact h
    fetch run op
  · refine singleStep {c with zero := equal x imm, carry := ge x imm, negative := (x-imm).msb} ⟨fit.y,fit.a,.inl rfl,.inl rfl⟩ (same _) ?_
    fetch run op
  · refine singleStep (c.cmp (c.ram ((b+x.toNat)%256))) ⟨fit.y,fit.a,.inl rfl,.inl rfl⟩ (same _) ?_
    fetch run op
  · refine singleStep (c.cmp (c.ram addr)) ⟨fit.y,fit.a,.inl rfl,.inl rfl⟩ (same _) ?_
    fetch run op
  · refine singleStep (c.lda (mask c.a imm)) (lda fit ?_ _) (same _) ?_
    · have h := fit.a.map (· &&& b)
      rw [show (c.a.toNat &&& b) = (mask c.a imm).toNat by rw [mask,BitVec.toNat_and,num]] at h
      exact h
    fetch run op
  · let d := {c.lda (c.a <<< 1) with carry := c.a.msb}
    have h := fit.a.map (fun a => (2*a)%256)
    rw [show (2*c.a.toNat)%256 = (c.a <<< 1).toNat by
      rw [BitVec.toNat_shiftLeft,Nat.shiftLeft_eq,Nat.mul_comm]] at h
    have l := lda fit h (s.pc+1)
    refine singleStep d ⟨l.y,l.a,l.z,?_⟩ (same _) ?_
    · rw [show d.carry = decide (c.a.toNat ≥ 128) from BitVec.msb_eq_decide c.a]
      exact fit.a.map (fun a => decide (a ≥ 128))
    fetch run op
  · let d := {c.lda (c.a >>> 1) with carry := c.a.getLsbD 0}
    have h := fit.a.map (· / 2)
    rw [show c.a.toNat/2 = (c.a >>> 1).toNat by rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]] at h
    have l := lda fit h (s.pc+1)
    refine singleStep d ⟨l.y,l.a,l.z,?_⟩ (same _) ?_
    · have low : ∀ a : Byte, a.getLsbD 0 = (a.toNat%2 == 1) := by decide +kernel
      change Has _ (c.a.getLsbD 0)
      rw [low]
      exact fit.a.map (fun a => a%2 == 1)
    fetch run op
  · refine singleStep {c with carry := false} ⟨fit.y,fit.a,fit.z,.inr rfl⟩ (same _) ?_
    fetch run op
  · refine singleStep (c.calculate imm true) ⟨fit.y,.inl rfl,.inl rfl,.inl rfl⟩ (same _) ?_
    fetch run op
  · refine singleStep (c.calculate (c.ram ((b+x.toNat)%256)) false) ⟨fit.y,.inl rfl,.inl rfl,.inl rfl⟩ (same _) ?_
    fetch run op
  · refine singleStep (c.calculate (c.ram addr) false) ⟨fit.y,.inl rfl,.inl rfl,.inl rfl⟩ (same _) ?_
    fetch run op
  · dsimp only at nonempty ⊢
    split at nonempty
    case isFalse => contradiction
    rename_i ok
    rw [ite_eq_left ok]
    refine singleStep (c.store b c.a) ⟨fit.y,fit.a,fit.z,fit.k⟩ (store _ _ ?_) ?_
    · simp at ok
      unfold mutableCell
      unfold b
      omega
    fetch run op
  · dsimp only at nonempty ⊢
    split at nonempty
    case isFalse => contradiction
    rename_i ok
    rw [ite_eq_left ok]
    refine singleStep (c.store ((b+x.toNat)%256) c.a) ⟨fit.y,fit.a,fit.z,fit.k⟩ (store _ _ ?_) ?_
    · simp at ok
      unfold mutableCell
      unfold b
      omega
    fetch run op
  · dsimp only at nonempty ⊢
    split at nonempty
    case isFalse => contradiction
    rename_i ok
    rw [ite_eq_left ok]
    refine singleStep (c.store addr c.a) ⟨fit.y,fit.a,fit.z,fit.k⟩ (store _ _ ?_) ?_
    · simp at ok
      unfold mutableCell
      unfold addr b
      omega
    fetch run op
  · dsimp only at nonempty ⊢
    split at nonempty
    case isFalse => contradiction
    rename_i ok
    rw [ite_eq_left ok]
    simp at ok
    let data := BitVec.ofNat 8 ((c.ram addr).toNat+1)
    refine singleStep {c.store addr data with zero := equal data 0, negative := data.msb}
      ⟨fit.y,fit.a,.inl rfl,fit.k⟩ (store _ _ ?_) ?_
    · unfold mutableCell addr b
      omega
    intro last ne post fuel
    rw [execute,ite_eq_right (run last ne),op]
    change (if addr < 0x800 then _ else _) = _
    rw [ite_eq_left (show addr < 0x800 by unfold addr b; omega)]
  · refine branchStep fit lo hi small (fit.k.map (!·)) ?_
    intro last ne post fuel
    rw [execute,ite_eq_right (run last ne),op]
    unfold inv
    rfl
  · refine branchStep fit lo hi small (fit.k) ?_
    fetch run op
  · refine branchStep fit lo hi small (fit.z.map (!·)) ?_
    intro last ne post fuel
    rw [execute,ite_eq_right (run last ne),op]
    unfold inv
    rfl
  · refine branchStep fit lo hi small (fit.z) ?_
    fetch run op
  · refine singleStep c ⟨fit.y,fit.a,fit.z,fit.k⟩ (same _) ?_
    fetch run op

/-- For every stop address and every fuel budget the interpreter
can skip the same prefix. Truncated subtraction leaves zero fuel
for a budget that ends before the first handoff. -/
structure Reaches (r : ROM) (x : Byte) (fuel : Nat) (s : State) (c : CPU)
    (t : State) (d : CPU) : Prop where
  endAt : stop t.pc = true
  fit : Fits t d
  keep : Keeps c.ram d.ram
  prefixRun : ∃ steps < fuel, ∀ last, stop last = true → ∀ post budget,
    execute r (.before last) post budget s.pc c x [] =
      execute r (.before last) post (budget-steps) t.pc d x []

theorem Reaches.result (run : Reaches r x fuel s c t d) (post : CPU → Bool) :
    execute r (.before t.pc) post fuel s.pc c x [] = post d := by
  obtain ⟨steps,lt,h⟩ := run.prefixRun
  rw [h t.pc run.endAt,show fuel-steps = fuel-steps-1+1 by omega,execute,ite_eq_left rfl]

theorem Reaches.first (run : Reaches r x fuel s c t d) :
    ∃ steps < fuel,
      (∀ last, stop last = true → ∀ post budget, budget ≤ steps →
        execute r (.before last) post budget s.pc c x [] = false) ∧
      ∀ post, execute r (.before t.pc) post (steps+1) s.pc c x [] = post d := by
  obtain ⟨steps,lt,h⟩ := run.prefixRun
  refine ⟨steps,lt,?_,?_⟩
  · intro last exit post budget small
    rw [h last exit,Nat.sub_eq_zero_of_le small,execute]
  intro post
  rw [h t.pc run.endAt,show steps+1-steps = 1 by omega,execute,ite_eq_left rfl]

theorem concrete (verified : verify r ptr i item fuel s = true) (fit : Fits s c)
    (slot : (x : Byte).toNat < 6) (ptrEq : pointer c.ram = ptr)
    (cur : (c.ram 0x739).toNat = i) :
    ∃ t d, Path r ptr i s t ∧ Reaches r x fuel s c t d := by
  induction fuel generalizing s c with
  | zero => contradiction
  | succ k ih =>
    by_cases stopNow : stop s.pc = true
    · exact ⟨s,c,.done stopNow,stopNow,fit,same _,0,by omega,fun _ _ _ _ => rfl⟩
    simp only [verify,stopNow,Bool.false_eq_true,↓reduceIte,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true]
      at verified
    obtain ⟨u,mem,b,sub,keep,stepEq⟩ := simulate fit slot ptrEq cur verified.1
    have p : pointer b.ram = ptr := by
      unfold pointer at *
      rw [← keep 0xe9 (by unfold mutableCell; decide),← keep 0xea (by unfold mutableCell; decide),ptrEq]
    have idx : (b.ram 0x739).toNat = i := by rw [← keep 0x739 (by unfold mutableCell; decide),cur]
    obtain ⟨t,d,tail,run⟩ := ih (verified.2 u mem) sub p idx
    refine ⟨t,d,.more (by simpa using stopNow) mem tail,run.endAt,run.fit,
      fun j safe => (keep j safe).trans (run.keep j safe),?_⟩
    obtain ⟨steps,small,eq⟩ := run.prefixRun
    refine ⟨steps+1,by omega,?_⟩
    intro last endAt post budget
    have ne : last ≠ s.pc := by rintro rfl; contradiction
    cases budget with
    | zero => simp only [Nat.zero_sub,execute]
    | succ b =>
      rw [stepEq last ne post b,eq last endAt post b,Nat.succ_sub_succ_eq_sub]

theorem Reaches.accumulator (run : Reaches r x fuel s c t d)
    (ok : matchesRecord item t = true) (single : t.pc = 0xc208) :
    t.a = some d.a.toNat := by
  rcases run.fit.a with empty|id
  · simp [matchesRecord,single,empty] at ok
  exact id

theorem fromCursor {raw : WarpRecord.Reader}
    (cert : WarpRecord.checked (reader r ptr raw) 0 stream = true)
    (safe : WarpCursor.Safe rom base) (short : stream.length < 256)
    (prev : WarpCursor.Trace rom base (reader r ptr raw) room w col edge f i live n v)
    (c : CPU) (slot : (x : Byte).toNat < 6) (ptrEq : pointer c.ram = ptr)
    (cur : (c.ram 0x739).toNat = i) :
    ∃ t d, Path r ptr i start t ∧ Reaches r x 96 start c t d ∧
      matchesRecord (reader r ptr raw i) t = true := by
  have ok := (WarpCursor.project cert safe short prev).2.1
  have valid := verified ok
  have init : Fits start c := ⟨.inl rfl,.inl rfl,.inl rfl,.inl rfl⟩
  obtain ⟨t,d,path,run⟩ := concrete valid init slot ptrEq cur
  exact ⟨t,d,path,run,(classify ok path).2⟩

end Speedrun.Warps.EnemyHead
#print axioms Speedrun.Warps.EnemyHead.Reaches.first
#print axioms Speedrun.Warps.EnemyHead.concrete
#print axioms Speedrun.Warps.EnemyHead.fromCursor
