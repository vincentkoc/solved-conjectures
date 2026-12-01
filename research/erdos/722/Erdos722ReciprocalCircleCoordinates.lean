import Erdos722ThreeCommonDirections
import Erdos722TestBlocksInCharts
import Erdos722NormalizedQuarticNuclei

/-! Reciprocating a finite circle at any incident point gives an affine
scalar line missing zero. The parametrization uses its actual direction. -/
namespace Erdos722.QuadraticCircleRigidity
open Finset OnePoint SublinePencils TransversalGrids ErasedDirections
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K] (E : Subfield K) [Fintype E]

theorem reciprocal_axis (A : Finset (OnePoint K)) (hA : A∈design E) (off : ∞∉A)
    (c : K) (hc : (↑c : OnePoint K)∈A) :
    ∃ d e : K,e≠0 ∧ (∀ u : E,d+(u:K)*e≠0) ∧
      ∀ x : K,x≠c → ((↑x : OnePoint K)∈A ↔ ∃ u : E,(x-c)⁻¹=d+(u:K)*e) := by
  let g := HoleGeometry.reciprocalChart c
  let B := move g A
  have hb : B∈design E := sends_projective E g _ A hA hc
  have hi : ∞∈B := (HoleGeometry.chart_pole c) ▸ (move_mem g A _).mpr hc
  obtain ⟨d,_,_,hd,_⟩ := block_two_finite E B hb hi
  obtain ⟨e,ne,line⟩ := block_direction E d B hb hi hd
  refine ⟨d,e,ne,?_,?_⟩
  · intro u eq
    have hz : (↑(0:K) : OnePoint K)∈B := (line _).mpr ⟨u,eq.symm⟩
    apply off
    apply (move_mem g A ∞).mp
    simpa only [g,HoleGeometry.chart_infty] using hz
  intro x ne
  have eq : g • (↑x : OnePoint K)=↑((x-c)⁻¹) := by simpa only [one_div] using HoleGeometry.chart_finite ne
  exact (move_mem g A _).symm.trans (eq ▸ line _)

theorem external_param (A : Finset (OnePoint K)) (hA : A∈design E) (off : ∞∉A)
    (c : K) (hc : (↑c : OnePoint K)∈A) :
    ∃ s z : K,s≠0 ∧ z∉E ∧ ∀ u : E,(↑(c+s*((u:K)-z)⁻¹) : OnePoint K)∈A := by
  obtain ⟨d,e,ne,avoid,line⟩ := reciprocal_axis E A hA off c hc
  let z := -d/e
  have out : z∉E := by
    intro hit
    apply avoid ⟨z,hit⟩
    dsimp [z]
    field_simp
    ring
  refine ⟨e⁻¹,z,inv_ne_zero ne,out,?_⟩
  intro u
  have nz : (u:K)-z≠0 := sub_ne_zero.mpr fun h ↦ out (h ▸ u.2)
  have non : c+e⁻¹*((u:K)-z)⁻¹≠c := by simpa only [ne_eq,add_eq_left,mul_eq_zero,inv_eq_zero,not_or] using And.intro ne nz
  apply (line _ non).mpr
  refine ⟨u,?_⟩
  rw [add_sub_cancel_left,mul_inv_rev,inv_inv,inv_inv]
  dsimp [z]
  field_simp
  ring

end Erdos722.QuadraticCircleRigidity

#print axioms Erdos722.QuadraticCircleRigidity.reciprocal_axis
#print axioms Erdos722.QuadraticCircleRigidity.external_param
