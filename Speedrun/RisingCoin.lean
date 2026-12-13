import Speedrun.RisingHeight

namespace Speedrun.Warps.Skid
open Selector

/-- Was the right foot call reached? Keep the left tile on the
stack and follow the carry branch immediately after classification. -/
def secondFoot (rom : ROM) (s : CPU) :=
  leftFoot rom s (fun t ↦ execute rom (.call 0xdd07 0xe3e8)
    (fun _ ↦ true) 4 0xdd04 t 0 [])

def coinEntry (s : CPU) (p : Nat) :=
  let t := ((s.store 0x6d 1).store 0x86 (BitVec.ofNat 8 (p-256))).store 0xeb 14
  (t.store 0xce 168).store 0x67d 0xc2

def CoinGate (rom : ROM) :=
  ∀ s p, 462 ≤ p → p < 474 → secondFoot rom (coinEntry s p) = false

/-- At side entry the six upper cells of column 29 are clear.
The bottom cell can hold the coin. In that case link the preceding
left foot to the same coin, pixel and height. -/
def ProbeMap (rom : ROM) (s : CPU) (p h : Nat) :=
  s.ram 0x6d = 1 ∧ s.ram 0x86 = BitVec.ofNat 8 (p-256) ∧
  s.ram 0xeb = 14 ∧ s.ram 0xce = BitVec.ofNat 8 h ∧
  s.ram 0x61d = 0 ∧ s.ram 0x62d = 0 ∧ s.ram 0x63d = 0 ∧
  s.ram 0x64d = 0 ∧ s.ram 0x65d = 0 ∧ s.ram 0x66d = 0 ∧
  (h = 168 → s.ram 0x67d = 0 ∨
    (s.ram 0x67d = 0xc2 ∧ ∃ t, secondFoot rom (coinEntry t p) = true))

theorem ProbeMap.setup (gate : CoinGate rom) (obs : ProbeMap rom s p h)
    (lo : 462 ≤ p) (hi : p < 474) (height : h ≤ 168) :
    s = sideColumn s p h := by
  obtain ⟨page,pixel,index,y,a,b,c,d,e,f,coin⟩ := obs
  have bottom (deep : ¬h < 168) : s.ram 0x67d = 0 := by
    rcases coin (by omega) with empty | ⟨_,t,reach⟩
    · exact empty
    rw [gate t p lo hi] at reach
    contradiction
  unfold sideColumn sideAt
  simp only [sameStore s _ _ page,sameStore s _ _ pixel,sameStore s _ _ index,
    sameStore s _ _ y,sameStore s _ _ a,sameStore s _ _ b,sameStore s _ _ c,
    sameStore s _ _ d,sameStore s _ _ e,sameStore s _ _ f]
  split
  · rfl
  rename_i deep
  exact (sameStore s _ _ (bottom deep)).symm

/-- The alternative to prescribing the probe heights. For each
potential gain, follow the vertical calls from the jump selector
and link the side probes to the resulting height. -/
def ArcUsing (probe : CPU → Nat → Nat → Prop) (rom : ROM) (x : Nat → Int) (a b : Nat) :=
  466*256 ≤ x (a+1) ∧ x (a+1) < 469*256 ∧
  ∃ raw j cpu, ∃ side : Nat → CPU, RiseStart rom x raw j a b cpu ∧
    ∀ i < riseCount (cpu.ram 0x700) j a b, raw i < x (a+1+i+1) →
      ∃ out y v, RiseArc rom cpu out y v (a+1+i-j) ∧
        (FootPass rom (v (a+1+i-j)) ∨
          (SidePass rom (raw i) (x (a+1+i+1)) (side i) ∧
            (462*256 ≤ raw i → raw i < 474*256 →
              probe (side i) (raw i/256).toNat (y (a+1+i-j)/256).toNat)))

def ArcCoverage (rom : ROM) := ArcUsing (ProbeMap rom) rom

theorem ArcUsing.project {probe : CPU → Nat → Nat → Prop} (cover : ArcUsing probe rom x a b)
    (read : ∀ s p h, 462 ≤ p → p < 474 → probe s p h → ProbeMap rom s p h) :
    ArcCoverage rom x a b := by
  obtain ⟨l,r,raw,j,cpu,side,base,paths⟩ := cover
  refine ⟨l,r,raw,j,cpu,side,base,?_⟩
  intro i hi gain
  obtain ⟨out,y,v,arc,pass⟩ := paths i hi gain
  refine ⟨out,y,v,arc,pass.imp_right fun ⟨sidePass,obs⟩ => ⟨sidePass,?_⟩⟩
  intro lo hi
  exact read _ _ _ (by omega) (by omega) (obs lo hi)

theorem ArcCoverage.clear (tree : JumpTree rom) (code : PlayerGravity rom)
    (feet : FootGate rom) (coin : CoinGate rom) (cover : ArcCoverage rom x a b) :
    ClearRise rom x a b := by
  obtain ⟨left,right,raw,j,cpu,side,base,paths⟩ := cover
  refine ⟨left,right,raw,j,cpu,side,⟨base,?_⟩,?_⟩
  · intro i h gain
    obtain ⟨out,y,v,arc,probe⟩ := paths i h gain
    exact ⟨out,v,arc.entry,arc.init,(arc.bounds tree code base h).1,probe.imp_right And.left⟩
  intro i h eq lo hi
  obtain ⟨out,y,v,arc,probe⟩ := paths i h (by omega)
  obtain ⟨steps,top,bottom,_⟩ := arc.bounds tree code base h
  rcases probe with foot | ⟨_,geometry⟩
  · have down := foot.down feet
    have time := base.impact.time
    have ages : ((cpu.ram 0x700).toNat < 16 → a+1+i-j < 10) ∧ a+1+i-j < 12 := by
      unfold riseCount at h
      split at h <;> omega
    have up := launchRising tree cpu out base.dry base.free base.pressed arc.entry base.low v
      arc.init steps ages.1 (fun _ ↦ ages.2)
    omega
  exact ⟨side i,(y (a+1+i-j)/256).toNat,by omega,by omega,
    (geometry lo hi).setup coin (by omega) (by omega) (by omega)⟩

end Speedrun.Warps.Skid
#print axioms Speedrun.Warps.Skid.ArcCoverage.clear
