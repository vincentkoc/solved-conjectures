import Green51QuotientRestrictionSampling
import Green51UniformEvaluationRows

/-! # exact joint incidence of a prescribed set under uniform Frobenius shears -/

open scoped Pointwise

open Finset Green51FibreBalance Green51QuarticGraphs Green51AdaptiveFlatIdentification
open scoped Classical

namespace Green51RandomFrobeniusShears

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I]

theorem subspace_sample (u : I → K) (nu : ∀ i,u i≠0) (S : Submodule F K)
    (V : Submodule F (I → F)) :
    (univ.filter (fun b : I → K => ∀ x : S,reciprocalMap u b (x:K)∈V)).card*
      2^(Module.finrank F S*Module.finrank F ((I → F) ⧸ V))=Fintype.card (I → K) := by
  classical
  let Q := (I → F) ⧸ V
  letI : Fintype Q := Fintype.ofFinite _
  letI : Fintype (S →ₗ[F] Q) := Fintype.ofInjective (fun l : S →ₗ[F] Q => (l : S → Q)) DFunLike.coe_injective
  let f := (restriction S V).comp (matrix u)
  have onto : Function.Surjective f := (restriction_onto S V).comp (matrix_onto u nu)
  have ch (b : I → K) : (∀ x : S,reciprocalMap u b (x:K)∈V) ↔ f b=0 := by
    constructor
    · intro h
      apply LinearMap.ext
      intro x
      exact (Submodule.Quotient.mk_eq_zero V).mpr (h x)
    · intro h x
      apply (Submodule.Quotient.mk_eq_zero V).mp
      exact DFunLike.congr_fun h x
  have eq : (univ.filter (fun b : I → K => ∀ x : S,reciprocalMap u b (x:K)∈V)) =
      univ.filter (fun b => f b∈({0} : Finset (S →ₗ[F] Q))) := by
    ext b
    simp only [mem_filter,mem_univ,true_and,mem_singleton]
    exact ch b
  have size : Fintype.card (S →ₗ[F] Q)=2^(Module.finrank F S*Module.finrank F ((I → F) ⧸ V)) := by
    rw [Module.card_eq_pow_finrank (K := F),ZMod.card,Module.finrank_linearMap]
  rw [eq,←size]
  simpa only [card_singleton,one_mul] using balanced_preimage f onto ({0} : Finset (S →ₗ[F] Q))

theorem subset_sample (u : I → K) (nu : ∀ i,u i≠0) (D : Finset K) (V : Submodule F (I → F)) :
    (univ.filter (fun b : I → K => ∀ x∈D,reciprocalMap u b x∈V)).card*
      2^(Module.finrank F (Submodule.span F (D : Set K))*Module.finrank F ((I → F) ⧸ V))=Fintype.card (I → K) := by
  classical
  let S := Submodule.span F (D : Set K)
  have eq : univ.filter (fun b : I → K => ∀ x∈D,reciprocalMap u b x∈V)=
      univ.filter (fun b : I → K => ∀ x : S,reciprocalMap u b (x:K)∈V) := by
    ext b
    simp only [mem_filter,mem_univ,true_and]
    constructor
    · intro h x
      have le : S ≤ V.comap (reciprocalMap u b) := Submodule.span_le.mpr h
      exact le x.property
    · intro h x hx
      exact h ⟨x,Submodule.subset_span (show x∈(D : Set K) from hx)⟩
  rw [eq]
  exact subspace_sample u nu S V

end Green51RandomFrobeniusShears

#print axioms Green51RandomFrobeniusShears.subspace_sample
#print axioms Green51RandomFrobeniusShears.subset_sample
