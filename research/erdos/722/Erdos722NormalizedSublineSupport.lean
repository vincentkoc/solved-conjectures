import Erdos722PunctureAdditionTest
import Erdos722ReciprocalFiniteSubspaces

/-! On a frame containing infinity, zero and one, closure at the first two
points determines a subfield in the given affine coordinate. -/

namespace Erdos722.TwoPunctures
open OnePoint Matrix Finset HoleGeometry
variable {K : Type*} [Field K] [DecidableEq K] [CharP K 2]
local instance : DecidableEq (OnePoint K) := inferInstanceAs (DecidableEq (Option K))

theorem normalized_support (U : Finset (OnePoint K))
    (hi : (∞ : OnePoint K)∈U) (h0 : (↑(0:K):OnePoint K)∈U) (h1 : (↑(1:K):OnePoint K)∈U)
    (ci : closedAt ∞ U) (c0 : closedAt (↑(0:K)) U) :
    ∃ S : Subfield K, ∀ p : OnePoint K, p∈U ↔ overField S p := by
  let g := reciprocalChart (0:K)
  let V := move g U
  have v0 : (↑(0:K):OnePoint K)∈V := by
    simpa only [g,chart_infty] using (mem_move g U ∞).mpr hi
  have vi : closedAt ∞ V := by
    simpa only [g,chart_pole] using (closedAt_move g (↑(0:K)) U).mpr c0
  let A := affineGroup U h0 ci
  let B := affineGroup V v0 vi
  let : Finite A := affineGroup_finite U h0 ci
  have invmap (x : K) (hx : x ≠ 0) :
      (↑(x⁻¹):OnePoint K)∈V ↔ (x:OnePoint K)∈U := by
    simpa only [g,chart_finite hx,sub_zero,one_div] using mem_move g U (↑x)
  have ab (x : K) (hx : x∈A) : x⁻¹∈B := by
    by_cases h : x=0
    · simpa only [h,_root_.inv_zero] using B.zero_mem
    · exact (invmap x h).mpr hx
  have ba (y : K) (hy : y∈B) : y⁻¹∈A := by
    by_cases h : y=0
    · simpa only [h,_root_.inv_zero] using A.zero_mem
    · exact (invmap y⁻¹ (inv_ne_zero h)).mp (by simpa only [inv_inv] using (show (y:OnePoint K)∈V from hy))
  obtain ⟨S,eq,_⟩ := finite_inverse_subfield A B h1 ab ba
  refine ⟨S,?_⟩
  intro p
  cases p with
  | infty => exact iff_of_true hi trivial
  | coe x =>
    change x∈A ↔ x∈S.toAddSubgroup
    rw [eq]

theorem frame_support (U : Finset (OnePoint K)) {t s a : OnePoint K}
    (ht : t∈U) (hs : s∈U) (ha : a∈U) (ts : t≠s) (ta : t≠a) (sa : s≠a)
    (ct : closedAt t U) (cs : closedAt s U) : isSubfieldLine U := by
  obtain ⟨g,gi,g0,g1⟩ := Sublines.exists_frame ts ta sa
  let V := move g⁻¹ U
  have hinfty : (∞:OnePoint K)∈V := (member_in_chart g U ∞).mpr (gi ▸ ht)
  have hz : (↑(0:K):OnePoint K)∈V := (member_in_chart g U _).mpr (g0 ▸ hs)
  have ho : (↑(1:K):OnePoint K)∈V := (member_in_chart g U _).mpr (g1 ▸ ha)
  have cov (p : OnePoint K) : closedAt p V ↔ closedAt (g • p) U := by
    rw [←closedAt_move g p V,show move g V = U from move_cancel g U]
  obtain ⟨S,mem⟩ := normalized_support V hinfty hz ho ((cov _).mpr (gi ▸ ct)) ((cov _).mpr (g0 ▸ cs))
  exact ⟨S,g,fun p ↦ (member_in_chart g U p).symm.trans (mem p)⟩

#print axioms normalized_support
#print axioms frame_support
end Erdos722.TwoPunctures
