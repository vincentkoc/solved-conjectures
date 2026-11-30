import Mathlib

/-! Projective square roots over an extension of degree five. -/

namespace Green74OddExtensionSquareRoots

variable {K F : Type*} [Field K] [Field F] [Algebra K F] [Finite F]

/-- In degree five the norm exponent is odd, also in even characteristic. -/
theorem odd_sum (q : ℕ) : Odd (∑ i ∈ Finset.range 5, q^i) := by
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, zero_add, pow_one]
  rcases Nat.even_or_odd q with ⟨t,rfl⟩ | ⟨t,rfl⟩
  · refine ⟨t+2*t^2+4*t^3+8*t^4,?_⟩
    ring
  · refine ⟨2+10*t+20*t^2+20*t^3+8*t^4,?_⟩
    ring

/-- Every nonzero element has a square root up to a nonzero scalar in
the base field. The scalar here is its field norm. -/
theorem representative (degree : Module.finrank K F=5) (a : F) (ha : a ≠ 0) :
    ∃ x : F, x ≠ 0 ∧ ∃ c : K, c ≠ 0 ∧ x^2 = algebraMap K F c * a := by
  let _ : FiniteDimensional K F := Module.Finite.of_finite
  obtain ⟨t,ht⟩ := odd_sum (Nat.card K)
  refine ⟨a^(t+1),pow_ne_zero _ ha,Algebra.norm K a,Algebra.norm_ne_zero_iff.mpr ha,?_⟩
  rw [FiniteField.algebraMap_norm_eq_pow_sum,degree,ht,← pow_succ,← pow_mul]
  congr 1
  omega

end Green74OddExtensionSquareRoots

#print axioms Green74OddExtensionSquareRoots.odd_sum
#print axioms Green74OddExtensionSquareRoots.representative
