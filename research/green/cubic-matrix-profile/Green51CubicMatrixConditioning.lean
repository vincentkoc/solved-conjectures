import Green51CubicProjectedCover
import Green51RandomShearSubspaceCounts

/-! # the exact distribution of the quotient map for fixed leading coefficients -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51PowerOrbitOptima
open Green51RandomFrobeniusShears Green51AdaptiveFlatIdentification Green51PowerSubspaceCovers
open scoped Classical

namespace Green51CubicMatrixProfile

variable {R U W : Type*} [Field R] [AddCommGroup U] [Module R U] [AddCommGroup W] [Module R W]

noncomputable def project (V : Submodule R W) : (U →ₗ[R] W) →+ (U →ₗ[R] (W ⧸ V)) where
  toFun A := V.mkQ.comp A
  map_zero' := by ext; simp
  map_add' A B := by ext; simp

theorem project_onto (V : Submodule R W) : Function.Surjective (project (U := U) V) := by
  obtain ⟨S,hS⟩ := V.mkQ.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr V.mkQ_surjective)
  intro A
  refine ⟨S.comp A,?_⟩
  ext x
  exact DFunLike.congr_fun hS (A x)

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

theorem uniform_projected (u : I → K) (nu : ∀ i,u i ≠ 0) (V : Submodule F (I → F))
    (T : Finset (K →ₗ[F] ((I → F) ⧸ V))) :
    (univ.filter (fun b : I → K => V.mkQ.comp (reciprocalMap u b)∈T)).card*
      Nat.card (K →ₗ[F] ((I → F) ⧸ V))=T.card*Fintype.card (I → K) := by
  letI : Fintype ((I → F) ⧸ V) := Fintype.ofFinite _
  letI : Fintype (K →ₗ[F] ((I → F) ⧸ V)) := Fintype.ofInjective
    (fun A : K →ₗ[F] ((I → F) ⧸ V) => (A : K → ((I → F) ⧸ V))) DFunLike.coe_injective
  rw [Nat.card_eq_fintype_card]
  exact balanced_preimage ((project V).comp (matrix u)) ((project_onto V).comp (matrix_onto u nu)) T

theorem conditional_count {m : ℕ} (hm : 2 ≤ m) (card : Fintype.card K=2^m)
    (u z : I → K) (nu : ∀ i,u i ≠ 0) (e : ℕ)
    (full : ∀ s : K,s ≠ 0 ↔ s∈orbit K (2^(e+m)-3)) :
    let V := (rightMap u 0 0).range
    let y := V.mkQ (-Green51CubicRelationRanks.parityVector K I)
    let M := K →ₗ[F] ((I → F) ⧸ V)
    (univ.filter (fun b : I → K => Covers u b z e)).card*Nat.card M =
      Nat.card {L : M // (y=0 → Function.Injective L) ∧ (y≠0 → y∉L.range)}*Fintype.card (I → K) := by
  let V := (rightMap u 0 0).range
  let y := V.mkQ (-Green51CubicRelationRanks.parityVector K I)
  let M := K →ₗ[F] ((I → F) ⧸ V)
  letI : Fintype ((I → F) ⧸ V) := Fintype.ofFinite _
  letI : Fintype M := Fintype.ofInjective (fun L : M => (L : K → ((I → F) ⧸ V))) DFunLike.coe_injective
  let good (L : M) := (y=0 → Function.Injective L) ∧ (y≠0 → y∉L.range)
  let T := univ.filter good
  have same : univ.filter (fun b : I → K => Covers u b z e) =
      univ.filter (fun b : I → K => V.mkQ.comp (reciprocalMap u b)∈T) := by
    ext b
    simpa only [mem_filter,mem_univ,true_and,T,good] using
      (projected_cover hm card u b z nu e full)
  have hcard : T.card = Nat.card {L : M // good L} := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_subtype _ |>.symm
  rw [same]
  exact (uniform_projected u nu V T).trans (by rw [hcard])

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.project
#print axioms Green51CubicMatrixProfile.project_onto
#print axioms Green51CubicMatrixProfile.uniform_projected
#print axioms Green51CubicMatrixProfile.conditional_count
