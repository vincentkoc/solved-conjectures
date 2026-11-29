import Erdos722ReachablePlanePartition
import Erdos722SimplePlaneFibreCount

/-! # Exact index-four intersection spectrum at every maximal four-fibre Steiner quadruple system -/
namespace Erdos722.PlaneSpectrum
open Equiv Finset FourPoint QuadCompletion QuadSwitch LatinFillings PathTransport MaximalMotions EditSpectrum
  IndexTwoMotions IndexFourMotions
open scoped Classical
noncomputable section
attribute [local instance] cubeOrder cubeDec
variable {d : ℕ}

theorem maximal_exact_spectrum (hd : 3≤d) (a : AllFillings d)
    (maximal : Nat.card (automorphisms (design d hd a))=4^(d+1)) :
    let n := 2^d
    let A := (planeSet hd a).card
    let R := (reached hd a).card
    (design d hd a).IsBlockDesign 3 4 ∧
    6*A=(4*n^2-1)*(4*n^2-2) ∧ 2*R+30*n=5*n^3+15*n^2+12 := by
  obtain ⟨g,_,pres⟩ := maximal_group_gauge hd a maximal
  obtain ⟨u,rfl⟩ := filling_from_gauge (pathArray d hd) a g fun t => (pres t).mpr
  let n := 2^d
  have n2 : 2≤n := (by decide : 2≤2^3).trans (Nat.pow_le_pow_right (by decide) hd)
  have N : 2^(d+1)=2*n := by rw [pow_succ,mul_comm]
  have q : 4^(d+1)=4*n^2 := by dsimp only [n];rw [pow_succ,←pow_mul, mul_comm d 2,pow_mul,mul_comm];rfl
  have B : Fintype.card (Block d)*4=n.choose 3 := by
    change Fintype.card ↥(cubeRule d).blocks*4=_
    rw [Fintype.card_coe]
    simpa [Cube,n] using triple_incidence_count (cubeRule d).isBlockDesign
  have blocks : 24*Fintype.card (Block d)=n*(n-1)*(n-2) := by
    calc 24*Fintype.card (Block d)=6*(Fintype.card (Block d)*4) := by ring
         _=_ := B ▸ triples_product n
  have simple := simple_family_count g
  dsimp only at simple ⊢
  rw [N] at simple
  refine ⟨(design_rank ..).1,?_,?_⟩
  · rw [planes_as_parameters,all_planes_card,q]
  · rw [partition_count hd g u]
    change 2*(60*Fintype.card (Block d)+n*(n-1)+(simpleFamily g).card)+30*n=_
    change _=5*n^3+15*n^2+12
    obtain ⟨k,e⟩ := Nat.exists_eq_add_of_le n2
    have k1 : n-1=k+1 := by omega
    have k2 : n-2=k := by omega
    have k3 : 2*n-1=2*k+3 := by omega
    have k4 : 2*n-2=2*k+2 := by omega
    rw [k1,k2,e] at blocks
    rw [k3,k4] at simple
    rw [k1,e]
    nlinarith only [blocks,simple]

theorem small_spectra :
    (∀ a : AllFillings 3,Nat.card (automorphisms (design 3 (by decide) a))=256 →
      (planeSet (by decide) a).card=10795 ∧ (reached (by decide) a).card=1646) ∧
    (∀ a : AllFillings 4,Nat.card (automorphisms (design 4 (by decide) a))=1024 →
      (planeSet (by decide) a).card=174251 ∧ (reached (by decide) a).card=11926) := by
  constructor <;> intro a h
  · obtain ⟨_,x,y⟩ := maximal_exact_spectrum (by decide) a h
    norm_num at x y
    omega
  · obtain ⟨_,x,y⟩ := maximal_exact_spectrum (by decide) a h
    norm_num at x y
    omega

#print axioms maximal_exact_spectrum
#print axioms small_spectra
end
end Erdos722.PlaneSpectrum