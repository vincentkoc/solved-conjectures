import Erdos722FoldedPrivateQuartets

/-! The support of blocks occurring in a single row identifies that row's pole. -/

namespace Erdos722.FoldedSystems
open Finset OnePoint
open scoped Classical
variable {K : Type*} [Field K] [Fintype K] [DecidableEq K] [CharP K 2]

def extendedPoints (e : K ≃ K) : OnePoint K ≃ OnePoint K := e.optionCongr

omit [DecidableEq K] in
theorem affine_transport (t : OnePoint K) (B : Finset K) (u b : K) (hu : u≠0) :
    B.map (affinePerm u b hu).toEmbedding ∈ row (extendedPoints (affinePerm u b hu) t) ↔ B∈row t := by
  cases t with
  | coe t => exact affine_row_finite B t u b hu
  | infty =>
    change B.map _ ∈ row (∞ : OnePoint K) ↔ _
    rw [mem_row,mem_row,card_map,sum_map]
    apply and_congr_right
    intro hc
    change (∑ x∈B,(u*x+b))=0 ↔ (∑ x∈B,x)=0
    rw [sum_add_distrib,←mul_sum,sum_const,hc]
    have four : (4:ℕ) • b = 0 := by
      rw [show 4=2+2 by decide,add_nsmul,CharTwo.add_self_eq_zero]
    rw [four,add_zero,mul_eq_zero,or_iff_right hu]

omit [DecidableEq K] [CharP K 2] in
theorem move_exclusive (e : K ≃ K) (v : OnePoint K ≃ OnePoint K)
    (maps : ∀ t B,B.map e.toEmbedding∈row (v t) ↔ B∈row t)
    {t : OnePoint K} {B : Finset K} (h : exclusive t B) : exclusive (v t) (B.map e.toEmbedding) := by
  refine ⟨(maps t B).mpr h.1,?_⟩
  intro s hs
  obtain ⟨r,rfl⟩ := v.surjective s
  exact congrArg v (h.2 r ((maps r B).mp hs))

theorem exclusive_support (hq : 11 ≤ Fintype.card K) (t : OnePoint K) (y : K) :
    (∃ B : Finset K,exclusive t B ∧ y∈B) ↔ (↑y : OnePoint K)≠t := by
  constructor
  · rintro ⟨B,hB,hy⟩ rfl
    exact exclusive_omits hB hy
  intro hy
  obtain ⟨B,hB⟩ := exclusive_exists t hq
  obtain ⟨x,hx⟩ := card_pos.mp (show 0<B.card by rw [((mem_row _ _).mp hB.1).1]; decide)
  have go (u b : K) (hu : u≠0) (hold : extendedPoints (affinePerm u b hu) t=t)
      (hit : u*x+b=y) : ∃ A : Finset K,exclusive t A ∧ y∈A := by
    have hh := move_exclusive (affinePerm u b hu) _ (fun s C ↦ affine_transport s C u b hu) hB
    rw [hold] at hh
    exact ⟨_,hh,mem_map.mpr ⟨x,hx,hit⟩⟩
  cases t with
  | infty => exact go 1 (y-x) one_ne_zero rfl (by ring)
  | coe t =>
    have tx : t≠x := fun e ↦ exclusive_omits hB (e ▸ hx)
    have ty : t≠y := fun e ↦ hy (congrArg OnePoint.some e.symm)
    obtain ⟨u,b,hu,ht,hx'⟩ := two_point_map tx ty
    exact go u b hu (congrArg OnePoint.some ht) hx'

#print axioms affine_transport
#print axioms move_exclusive
#print axioms exclusive_support
end Erdos722.FoldedSystems
