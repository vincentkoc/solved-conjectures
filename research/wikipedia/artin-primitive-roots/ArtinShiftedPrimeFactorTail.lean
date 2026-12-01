import ArtinLocalProductTruncation

/-! Large prime factors in a shifted prime row and the reciprocal main-term tail. -/

set_option pp.fullNames true

open Finset
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

theorem large_prime_factors {n D Y : ℕ} (pos : 0 < n) (bound : n ≤ Y)
    (fourth : Y < (D+1)^4) :
    ((n.primeFactors.filter (fun q => D < q)).card ≤ 4) := by
  classical
  let T := n.primeFactors.filter (fun q => D < q)
  have lo : (D+1)^T.card ≤ ∏ q ∈ T, q := by
    rw [←prod_const]
    apply prod_le_prod'
    intro q hq
    exact Nat.succ_le_of_lt (mem_filter.mp hq).2
  have hi : ∏ q ∈ T, q ∣ n :=
    (prod_dvd_prod_of_subset _ _ id (filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
  have upper := Nat.le_of_dvd pos hi
  have ne : 1 ≤ D+1 := by omega
  change T.card ≤ 4
  by_contra! bad
  have pw := Nat.pow_le_pow_right ne (show 4 ≤ T.card by omega)
  omega

theorem large_reciprocals {n D Y : ℕ} (dp : 0 < D) (pos : 0 < n) (bound : n ≤ Y)
    (fourth : Y < (D+1)^4) :
    ∑ q ∈ n.primeFactors with D < q, (q:ℝ)⁻¹ ≤ 4/(D:ℝ) := by
  calc
    _ ≤ ∑ _ ∈ n.primeFactors.filter (fun q => D < q), (D:ℝ)⁻¹ := by
      apply sum_le_sum
      intro q hq
      exact inv_anti₀ (by exact_mod_cast dp) (by exact_mod_cast (mem_filter.mp hq).2.le)
    _ ≤ _ := by
      simp only [sum_const,nsmul_eq_mul,div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast large_prime_factors pos bound fourth) (by positivity)

theorem reciprocal_tail (K D : ℕ) (kp : 0 < K) :
    ∑ q ∈ Ioc K D, 1/((q:ℝ)*(q-1)) ≤ (K:ℝ)⁻¹ := by
  have telescope (N : ℕ) (le : K ≤ N) :
      (∑ q ∈ Ioc K N, 1/((q:ℝ)*(q-1))) = (K:ℝ)⁻¹-(N:ℝ)⁻¹ := by
    induction N,le using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [Finset.sum_Ioc_succ_top hn,ih]
      push_cast
      have hp : (0:ℝ)<n := by exact_mod_cast kp.trans_le hn
      simp only [add_sub_cancel_right]
      field_simp [hp.ne']
      ring
  by_cases kd : K ≤ D
  · rw [telescope D kd];linarith [show (0:ℝ)≤(D:ℝ)⁻¹ by positivity]
  · simp [Ioc_eq_empty_of_le (by omega : D ≤ K)]

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.large_prime_factors
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.large_reciprocals
#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.reciprocal_tail

end ArtinPrimitiveRootsConjecture.TranslatedVariance
