import Green51FrobeniusRankCoverCriterion
import Green51ReciprocalRelationTests
import Green51FrobeniusCriticalExponent

/-! # the two trace coefficients for a subset of Frobenius graph observations -/

open scoped Pointwise

open Finset Green51FibreBalance Green51CubicRelationRanks Green51TwistedGraphs
open Green51QuarticGraphs Green51FrobeniusCubicOrbit Green51PowerSubspaceCovers
open scoped Classical BigOperators

namespace Green51EvenRelationCovers

variable {K I : Type*} [Field K] [CharP K 2] [Algebra F K] [Fintype K] [Fintype I] [DecidableEq K]

theorem reciprocal_coefficient (u b : I → K) (S : Finset I) :
    coefficient (reciprocalMap u b) (subsetForm S) = ∑ i ∈ S, b i/u i := by
  apply unique_coefficient
  intro y
  rw [subset_eval, Finset.sum_mul, map_sum]
  rfl

theorem two_coefficients (u b : I → K) (S : Finset I) (p : K×K) :
    subsetForm S (modelMap u b p) =
      Algebra.trace F K ((∑ i ∈ S, b i/u i)*p.1) +
        Algebra.trace F K ((∑ i ∈ S, (u i)⁻¹)*p.2) := by
  change subsetForm S (reciprocalMap u b p.1 + rightMap u 0 0 p.2) = _
  rw [map_add, coefficient_eval, reciprocal_coefficient,
      coefficient_eval (rightMap u 0 0), right_coefficient]

theorem trace_annihilator (c : K) (h : ∀ x, Algebra.trace F K (c*x) = 0) : c = 0 := by
  by_contra nz
  obtain ⟨w, target⟩ := Algebra.trace_surjective F K 1
  have test := h (w/c)
  rw [show c*(w/c)=w by field_simp, target] at test
  exact one_ne_zero test

theorem vanishing_subset (u b : I → K) (S : Finset I) :
    (∀ p, subsetForm S (modelMap u b p) = 0) ↔
      (∑ i ∈ S, (u i)⁻¹) = 0 ∧ (∑ i ∈ S, b i/u i) = 0 := by
  constructor
  · intro zero
    constructor
    · apply trace_annihilator
      intro x
      simpa only [two_coefficients,mul_zero,map_zero,zero_add] using zero (0,x)
    · apply trace_annihilator
      intro x
      simpa only [two_coefficients,mul_zero,map_zero,add_zero] using zero (x,0)
  · rintro ⟨hr,hb⟩ p
    rw [two_coefficients,hr,hb,zero_mul,zero_mul,map_zero,zero_add]

end Green51EvenRelationCovers

#print axioms Green51EvenRelationCovers.reciprocal_coefficient
#print axioms Green51EvenRelationCovers.two_coefficients
#print axioms Green51EvenRelationCovers.trace_annihilator
#print axioms Green51EvenRelationCovers.vanishing_subset
