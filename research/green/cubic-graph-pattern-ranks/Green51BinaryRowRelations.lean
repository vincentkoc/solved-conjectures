import Green51CubicShearCompressionRank
import Green51QuarticTraceObservations
import Mathlib.LinearAlgebra.StdBasis

/-! # binary relations among the reciprocal leading coefficients -/

open scoped Pointwise

open Finset Green51FibreBalance Green51TwistedGraphs Green51QuarticGraphs
open scoped Classical BigOperators

namespace Green51CubicRelationRanks

variable {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]

noncomputable def subsetForm (S : Finset I) : Module.Dual F (I → F) :=
  ∑ i∈S,LinearMap.proj i

theorem subset_eval (S : Finset I) (v : I → F) : subsetForm S v=∑ i∈S,v i := by
  simp only [subsetForm,LinearMap.sum_apply,LinearMap.proj_apply]

theorem all_subsets (l : Module.Dual F (I → F)) : ∃ S : Finset I,l=subsetForm S := by
  classical
  let S := univ.filter (fun i : I => l (Pi.single i (1:F))=1)
  refine ⟨S,(Pi.basisFun F I).ext (fun i => ?_)⟩
  rw [Pi.basisFun_apply,subset_eval]
  have single : (∑ j∈S,Pi.single i (1:F) j)=if i∈S then 1 else 0 := by
    simp [Pi.single_apply]
  rw [single]
  by_cases one : l (Pi.single i (1:F))=1
  · simp [S,one]
  · have zero : l (Pi.single i (1:F))=0 :=
      ((by decide : ∀ x:F,x=0 ∨ x=1) _).resolve_right one
    simp [S,zero]

theorem unique_coefficient (A : K →ₗ[F] (I → F)) (l : Module.Dual F (I → F)) (w : K)
    (eq : ∀ y,l (A y)=Algebra.trace F K (w*y)) : coefficient A l=w := by
  apply ((Algebra.traceForm F K).toDual (traceForm_nondegenerate F K)).injective
  ext y
  change Algebra.trace F K (coefficient A l*y)=Algebra.trace F K (w*y)
  rw [←coefficient_eval,eq]

theorem right_coefficient (u b a : I → K) (S : Finset I) :
    coefficient (rightMap u b a) (subsetForm S)=∑ i∈S,(u i)⁻¹ := by
  apply unique_coefficient
  intro y
  rw [subset_eval,Finset.sum_mul,map_sum]
  apply sum_congr rfl
  intro i _
  change Algebra.trace F K ((y+b i*0+a i*0^2)/u i)=_
  simp [div_eq_mul_inv,mul_comm]

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.subset_eval
#print axioms Green51CubicRelationRanks.all_subsets
#print axioms Green51CubicRelationRanks.unique_coefficient
#print axioms Green51CubicRelationRanks.right_coefficient
