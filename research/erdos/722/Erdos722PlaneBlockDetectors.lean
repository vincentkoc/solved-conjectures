import Erdos722NineLocalPlaneTests
import Erdos722ScalarKernelSites
import Erdos722OrderedQuotientFrames

/-! # Detecting the base block of an index-four subgroup from its scalar evaluations -/
namespace Erdos722.PlaneSpectrum
open Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

abbrev ScalarWord := Fin 3 → ZMod 2

def probe (P : Word →+ Fibre) (z : ScalarWord) : Fibre × Fibre :=
  (P (fun i => z i • (1,0)),P (fun i => z i • (0,1)))

def DetectsBlock (P : Word →+ Fibre) := ∀ z,probe P z=0 → z=0

theorem read_probe (B : Block d) (P : Word →+ Fibre) (z : Scalars d) :
    rowMap (P.comp (restriction B)) z=probe P (scalarRead B z) := by
  have eq (w : Fibre) : restriction B (liftScalar w z)=(fun j => scalarRead B z j • w) := funext (restrict_scalar B z w)
  change (P (restriction B _),P (restriction B _))=_
  rw [eq,eq];rfl

theorem detects_iff (B : Block d) (P : Word →+ Fibre) (h : DetectsBlock P) (z : Scalars d) :
    rowMap (P.comp (restriction B)) z=0 ↔ scalarRead B z=0 := by
  rw [read_probe]
  exact ⟨h _,fun eq => by rw [eq];simp [probe];exact P.map_zero⟩

theorem detected_block_unique (hd : 3≤d) (g : Gauge d) {B C : Block d} {P Q : Word →+ Fibre}
    (hp : DetectsBlock P) (hq : DetectsBlock Q)
    (eq : jointCut g (P.comp (restriction B))=jointCut g (Q.comp (restriction C))) : B=C := by
  have both (v : Datum d) := equal_kernel g eq v
  have transfer (z : Scalars d) : scalarRead B z=0 ↔ scalarRead C z=0 := by
    rw [←detects_iff B P hp,←detects_iff C Q hq]
    change (_,_)=(0,0) ↔ (_,_)=(0,0)
    simp only [Prod.mk.injEq]
    exact (both _).and (both _)
  apply Subtype.ext
  ext x
  rw [←kernel_reads_site hd,←kernel_reads_site hd]
  exact forall_congr' fun z => by rw [transfer]

attribute [-instance] cubeOrder cubeDec

def atom (x y : Fibre) : Fibre×Fibre := ((x.1,y.1),(x.2,y.2))
def tag (w : Fibre×Fibre) := digit (w.1.1,w.2.1)+4*digit (w.1.2,w.2.2)
theorem tag_add : ∀ x y,tag (x+y)=tag x ^^^ tag y := by decide +kernel
theorem tag_zero : ∀ x,tag x=0 ↔ x=0 := by decide +kernel

theorem probe_sum (a b : CharCode) (z : ScalarWord) :
    probe (matrix a b) z=∑ i,if z i=0 then 0 else atom (unpack a i) (unpack b i) := by
  have term (u v : Fibre) (s : ZMod 2) : ((dot u (s • ((1,0):Fibre)),dot v (s • ((1,0):Fibre))),
      (dot u (s • ((0,1):Fibre)),dot v (s • ((0,1):Fibre))))=(if s=0 then 0 else atom u v) :=
    (by decide +kernel : ∀ u v : Fibre,∀ s : ZMod 2,((dot u (s • ((1,0):Fibre)),dot v (s • ((1,0):Fibre))),
      (dot u (s • ((0,1):Fibre)),dot v (s • ((0,1):Fibre))))=(if s=0 then 0 else atom u v)) u v s
  rw [Fin.sum_univ_three]
  simp only [←term]
  change ((∑ i : Fin 3,dot (unpack a i) (z i • ((1,0):Fibre)),∑ i : Fin 3,dot (unpack b i) (z i • ((1,0):Fibre))),
    (∑ i : Fin 3,dot (unpack a i) (z i • ((0,1):Fibre)),∑ i : Fin 3,dot (unpack b i) (z i • ((0,1):Fibre))))=_
  simp only [Fin.sum_univ_three,Prod.mk_add_mk]

def toggled (u v w : ℕ) (z : ScalarWord) : ℕ :=
  (if z 0=0 then 0 else u) ^^^ (if z 1=0 then 0 else v) ^^^ (if z 2=0 then 0 else w)

theorem probe_tag (a b : CharCode) (z : ScalarWord) :
    tag (probe (matrix a b) z)=toggled (axisNumber a b 0) (axisNumber a b 1) (axisNumber a b 2) z := by
  have term (i : Fin 3) : tag (if z i=0 then 0 else atom (unpack a i) (unpack b i))=
      (if z i=0 then 0 else axisNumber a b i) := by
    rw [axis_number]
    split_ifs
    · rfl
    · rfl
  rw [probe_sum,Fin.sum_univ_three,tag_add,tag_add,term 0,term 1,term 2]
  rfl

def independentAxes (a b : ℕ) : Bool :=
  let u := axisNumber a b 0
  let v := axisNumber a b 1
  let w := axisNumber a b 2
  u != 0 && v != 0 && w != 0 && u != v && u != w && v != w && (u^^^v) != w

theorem axes_iff (a b : CharCode) : independentAxes a b=true ↔ DetectsBlock (matrix a b) := by
  have finite : ∀ u v w : Fin 16,
      (u.val != 0 && v.val != 0 && w.val != 0 && u.val != v.val && u.val != w.val && v.val != w.val && (u.val^^^v.val) != w.val)=true ↔
      ∀ z : ScalarWord,toggled u.val v.val w.val z=0 → z=0 := by
    set_option maxRecDepth 12000 in
    set_option maxHeartbeats 5000000 in
    decide +kernel
  have bound (j : Fin 3) : axisNumber a b j<16 := by
    unfold axisNumber
    omega
  have hp := finite ⟨_,bound 0⟩ ⟨_,bound 1⟩ ⟨_,bound 2⟩
  change independentAxes a b=true ↔ ∀ z,toggled (axisNumber a b 0) (axisNumber a b 1) (axisNumber a b 2) z=0 → z=0 at hp
  rw [hp]
  change _ ↔ ∀ z,probe (matrix a b) z=0 → z=0
  apply forall_congr'
  intro z
  rw [←probe_tag a b z,tag_zero]

#print axioms detected_block_unique
#print axioms axes_iff
end
end Erdos722.PlaneSpectrum
