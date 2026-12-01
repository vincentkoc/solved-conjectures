import SmithCommonCutoffCounts
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Choosing a product of small distinct primes for every sufficiently large cutoff. -/

set_option pp.fullNames true

namespace SmithNumber.MultipleCounts

open Real Filter Finset

theorem prime_supply {L : ℝ} (hL : 64 ≤ L) :
    L / log L ≤ (Nat.primeCounting ⌊16*L⌋₊ : ℝ) := by
  have lp : 0 < L := by linarith
  have logp : 0 < log L := log_pos (by linarith)
  have hl16 := log_le_log (by norm_num : (0:ℝ)<16) (show 16 ≤ L by linarith)
  have hsum := log_le_log (show 0 < 16*L+2 by linarith) (show 16*L+2 ≤ 32*L by linarith)
  rw [log_mul (by norm_num) lp.ne'] at hsum
  have hbig : log (16*L+2) ≤ 2*L := by
    linarith [log_le_self (by norm_num : (0:ℝ) ≤ 32),log_le_self lp.le]
  apply le_trans _ (Chebyshev.pi_ge' (x:=16*L) (by linarith))
  rw [div_le_div_iff₀ logp (log_pos (by linarith : 1 < 16*L)), log_mul (by norm_num) lp.ne']
  have hn : 2*L ≤ (16*L-1)*log 2 - log (16*L+2) := by
    have h2 : (1:ℝ)/2 ≤ log 2 := by linarith [log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left h2 (show 0 ≤ 16*L-1 by linarith)]
  nlinarith [mul_le_mul_of_nonneg_right hn logp.le, mul_le_mul_of_nonneg_right hl16 lp.le]

theorem log_scale_tendsto : Tendsto (fun L : ℝ => L/log L) atTop atTop := by
  apply tendsto_atTop.2
  intro B
  have pos : 0 < |B|+1 := by positivity
  filter_upwards [eventually_ge_atTop (2:ℝ), Real.isLittleO_log_id_atTop.bound (inv_pos.mpr pos)] with L hL h
  have lp : 0 < log L := log_pos (by linarith)
  simp only [Real.norm_eq_abs,abs_of_pos lp,id_eq,abs_of_nonneg (show 0 ≤ L by linarith)] at h
  rw [inv_mul_eq_div] at h
  have bound := (le_div_iff₀ pos).mp h
  rw [le_div_iff₀ lp]
  nlinarith [mul_le_mul_of_nonneg_right (le_abs_self B) lp.le]

theorem small_prime_product {M r : ℕ} (h : r ≤ Nat.primeCounting M) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime) ∧ P.card = r ∧ (∏ p ∈ P,p) ≤ M^r := by
  rw [← Nat.primesLE_card_eq_primeCounting] at h
  obtain ⟨P,sub,card⟩ := Finset.exists_subset_card_eq h
  refine ⟨P,fun p hp => (Nat.mem_primesLE.mp (sub hp)).2,card,?_⟩
  rw [← card]
  exact prod_le_pow_card P id M (fun p hp => (Nat.mem_primesLE.mp (sub hp)).1)

#print axioms SmithNumber.MultipleCounts.prime_supply
#print axioms SmithNumber.MultipleCounts.log_scale_tendsto
#print axioms SmithNumber.MultipleCounts.small_prime_product

end SmithNumber.MultipleCounts
