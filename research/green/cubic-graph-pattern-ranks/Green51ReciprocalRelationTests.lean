import Green51BinaryRowRelations
import Mathlib.LinearAlgebra.Dual.Lemmas
import Green51LowRankCubicShears

/-! # which observation vectors lie in the reciprocal trace image -/

open scoped Pointwise

open Finset Green51FibreBalance Green51TwistedGraphs Green51QuarticGraphs Green51CompressedCubicRows
open scoped Classical BigOperators

namespace Green51CubicRelationRanks

variable {I K : Type*} [Fintype I] [Field K] [CharP K 2] [Algebra F K] [Fintype K]

theorem range_iff_relations (A : K →ₗ[F] (I → F)) (w : I → F) :
    w∈A.range ↔ ∀ S : Finset I,coefficient A (subsetForm S)=0 → ∑ i∈S,w i=0 := by
  constructor
  · rintro ⟨y,rfl⟩ S rel
    rw [←subset_eval,coefficient_eval,rel,zero_mul,map_zero]
  · intro tests
    by_contra no
    obtain ⟨l,ne,ann⟩ := Submodule.exists_dual_map_eq_bot_of_notMem no inferInstance
    obtain ⟨S,rfl⟩ := all_subsets l
    have zero : coefficient A (subsetForm S)=0 := by
      apply unique_coefficient
      intro y
      rw [zero_mul,map_zero]
      have mem : subsetForm S (A y) ∈ A.range.map (subsetForm S) :=
        ⟨A y,⟨y,rfl⟩,rfl⟩
      simpa only [ann,Submodule.mem_bot] using mem
    exact ne ((subset_eval S w).trans (tests S zero))

theorem right_range (u b a : I → K) (w : I → F) :
    w∈(rightMap u b a).range ↔ ∀ S : Finset I,(∑ i∈S,(u i)⁻¹)=0 → ∑ i∈S,w i=0 := by
  simpa only [right_coefficient] using range_iff_relations (rightMap u b a) w

theorem shear_coefficient (u : I → K) (L : K →ₗ[F] (I → K)) (S : Finset I) (h : K) :
    scalarMap ((forms u).comp L) (subsetForm S) h=∑ i∈S,(L h) i/u i := by
  change coefficient (forms u (L h)) (subsetForm S)=_
  apply unique_coefficient
  intro y
  rw [subset_eval,Finset.sum_mul,map_sum]
  rfl

end Green51CubicRelationRanks

#print axioms Green51CubicRelationRanks.range_iff_relations
#print axioms Green51CubicRelationRanks.right_range
#print axioms Green51CubicRelationRanks.shear_coefficient
