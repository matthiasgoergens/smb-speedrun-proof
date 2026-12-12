import Speedrun.Selector

namespace Speedrun.Selector.AreaLoop

def setup (r : ROM) (s : CPU) (test : RAM → Bool) :=
  execute r (.call 0x94d9 0x9be1) (fun t =>
    execute r .rts (fun u =>
      execute r (.before 0x94e0) (fun v => test v.ram) 3 0x94dc u 0 [])
      16 0x9be1 t 0 []) 2 0x94d6 s 0 []

def prepare (r : ROM) (s : CPU) (x : Byte) (test : RAM → Bool) :=
  execute r (.before 0x94f7) (fun u => test u.ram) 16 0x94e0 s x []

def advance (r : ROM) (s : CPU) (x : Byte) (test : RAM → Bool) :=
  execute r (.before 0x9501) (fun u => test u.ram) 8 0x94f9 s x []

def stable (m n : RAM) :=
  n 7 == 5 && n 0x71f == m 0x71f && n 0x773 == m 0x773

def ending (r : ROM) :=
  r 0x94f7 = 0x91 ∧ r 0x94f8 = 6 ∧
  r 0x9501 = 0x90 ∧ 0x9503 + r 0x9502 = 0x94e0 + 256 ∧ r 0x9503 = 0x60

structure Code (r : ROM) : Prop where
  init : ∀ s, (s.ram 0x6a0).toNat < 32 → setup r s (stable s.ram) = true
  prep : ∀ s x test, prepare r s x test = test (s.store 0 s.y).ram
  next : ∀ s x test, advance r s x test = test s.ram
  ends : ending r

/-- Effective address of STA ($06),Y, with a free byte for Y. -/
def address (m : RAM) (y : Byte) :=
  ((m 6).toNat + 256 * (m 7).toNat + y.toNat) % 65536

/-- Keep only RAM at the instruction boundaries. Allow both outcomes
of BCC at $9501 and any accumulator and Y at the indirect store. -/
inductive Rows (r : ROM) : RAM → RAM → Prop where
  | done : Rows r n n
  | step (s t : CPU) (x y b z : Byte) (u v : RAM) :
      (∀ test, prepare r s x test = test u) →
      t.ram = (fun i => if i = address u y then b else u i) →
      (∀ test, advance r t z test = test v) →
      Rows r v n → Rows r s.ram n

def Run (r : ROM) (m n : RAM) :=
  ∃ s u, s.ram = m ∧ (m 0x6a0).toNat < 32 ∧
    (∀ test, setup r s test = test u) ∧ Rows r u n

theorem bounds {u : RAM} (high : u 7 = 5) (y : Byte) :
    0x500 ≤ address u y ∧ address u y ≤ 0x6fe := by
  unfold address
  rw [high]
  have h := (u 6).isLt
  have k := y.isLt
  change (u 6).toNat < 256 at h
  change y.toNat < 256 at k
  change 0x500 ≤ ((u 6).toNat + 256 * 5 + y.toNat) % 65536 ∧
    ((u 6).toNat + 256 * 5 + y.toNat) % 65536 ≤ 0x6fe
  omega

theorem preserve (code : Code r) (run : Run r m n) :
    n 0x71f = m 0x71f ∧ n 0x773 = m 0x773 := by
  obtain ⟨s,u,rfl,small,init,rows⟩ := run
  have start := code.init s small
  rw [init] at start
  suffices ∀ a b, Rows r a b → stable s.ram a = true → stable s.ram b = true by
    have h := this u n rows start
    simp [stable] at h
    exact ⟨h.1.2,h.2⟩
  intro a b tr
  induction tr with
  | done => exact id
  | step state t x y value z before after prep store next tail ih =>
    intro ok
    have ready := prep (stable s.ram)
    rw [code.prep] at ready
    have prior : stable s.ram before = true := by
      rw [← ready]
      exact ok
    have page : before 7 = 5 := by simp [stable] at prior; exact prior.1.1
    obtain ⟨lo,hi⟩ := bounds page y
    have a : 7 ≠ address before y := by omega
    have b : 0x71f ≠ address before y := by omega
    have c : 0x773 ≠ address before y := by omega
    have eq := next (stable s.ram)
    rw [code.next] at eq
    have done : stable s.ram after = true := by
      rw [← eq,store]
      simpa [stable,a,b,c] using prior
    exact ih done

end Speedrun.Selector.AreaLoop
#print axioms Speedrun.Selector.AreaLoop.preserve
