import ArtinTruncationRangeBounds

/-! Uniform finite error for the total local mean through a prime cutoff. -/

set_option pp.fullNames true

open Finset
namespace ArtinPrimitiveRootsConjecture.TranslatedVariance

noncomputable def truncatedTotal (K X : ℕ) : ℝ :=
  ∑ p ∈ X.primesLE, truncation K.primesLE p

theorem total_error {K D X : ℕ} (kp : 0 < K) (dp : 0 < D) (fourth : X < (D+1)^4) :
    0 ≤ truncatedTotal K X - totalMean X ∧
    truncatedTotal K X - totalMean X ≤
      (K:ℝ)+X.primeCounting*(2/(K:ℝ)+4/(D:ℝ)) + ∑ q ∈ Icc 1 D, error X q := by
  classical
  have eq : truncatedTotal K X - totalMean X =
      ∑ p ∈ X.primesLE, (truncation K.primesLE p - mean p) := by
    simp [truncatedTotal,totalMean,sum_sub_distrib]
  rw [eq]
  constructor
  · apply sum_nonneg
    intro p hp
    exact (truncate_mean (Nat.prime_of_mem_primesLE hp) _ (fun q => Nat.prime_of_mem_primesLE)).1
  have all := sum_le_sum (fun p hp => row_bound kp dp hp fourth)
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.primesLE_card_eq_primeCounting] at all
  have small : (∑ p ∈ X.primesLE, if p ≤ K then (1:ℝ) else 0) ≤ K := by
    rw [←sum_filter];simp only [sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (show (X.primesLE.filter (· ≤ K)).card ≤ K by
      have card : (Icc 1 K).card = K := by simp
      apply le_trans _ card.le
      apply card_le_card
      intro p hp
      exact mem_Icc.mpr ⟨(Nat.prime_of_mem_primesLE (mem_filter.mp hp).1).one_le,(mem_filter.mp hp).2⟩)
  have swap :
      (∑ p ∈ X.primesLE, ∑ q ∈ (Ioc K D).filter Nat.Prime, if q ∣ p-1 then (q:ℝ)⁻¹ else 0) =
      ∑ q ∈ (Ioc K D).filter Nat.Prime, (q:ℝ)⁻¹*progression X q := by
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    rw [←sum_filter]
    simp [progression,mul_comm]
  rw [swap] at all
  have medium := medium_sum X K D kp
  simp only [div_eq_mul_inv] at *
  linarith only [small,all,medium]

#print axioms ArtinPrimitiveRootsConjecture.TranslatedVariance.total_error

end ArtinPrimitiveRootsConjecture.TranslatedVariance
