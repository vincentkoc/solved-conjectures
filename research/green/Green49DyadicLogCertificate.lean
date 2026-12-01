import Green49BallCoverThreshold

/-! # A rational certificate at ball radius density 1/144 -/

open Real Finset
namespace Green49DyadicLogCertificate

open Green49BallCoverThreshold

private theorem close_log :
    0.117783035 < log (9/8:ℝ) ∧ log (9/8:ℝ) < 0.117783037 := by
  have h := abs_log_sub_add_sum_range_le (x := -(1/8:ℝ)) (by norm_num) 10
  norm_num [sum_range_succ] at h
  rcases abs_le.mp h with ⟨lo,hi⟩
  constructor <;> linarith

private theorem small_logs :
    -0.00696867 < log (1-1/144:ℝ) ∧ log (1-1/144:ℝ) < -0.006968669 ∧
    -0.013986242 < log (1-1/72:ℝ) ∧ log (1-1/72:ℝ) < -0.013986241 := by
  have a := abs_log_sub_add_sum_range_le (x := (1/144:ℝ)) (by norm_num) 5
  have b := abs_log_sub_add_sum_range_le (x := (1/72:ℝ)) (by norm_num) 5
  norm_num [sum_range_succ] at a b ⊢
  obtain ⟨alo,ahi⟩ := abs_le.mp a
  obtain ⟨blo,bhi⟩ := abs_le.mp b
  constructor <;> [skip; constructor <;> [skip; constructor]] <;> linarith

theorem entropy_intervals :
    0.041432866 < binEntropy (1/144) ∧ binEntropy (1/144) < 0.041432871 ∧
    0.073190127 < binEntropy (1/72) ∧ binEntropy (1/72) < 0.073190132 := by
  have a : log (144:ℝ) = 7*log 2 + log (9/8:ℝ) := by
    rw [show (144:ℝ) = 2^7*(9/8) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  have b : log (72:ℝ) = 6*log 2 + log (9/8:ℝ) := by
    rw [show (72:ℝ) = 2^6*(9/8) by norm_num, log_mul (by norm_num) (by norm_num), log_pow]
    norm_num
  obtain ⟨m1,m2,m3,m4⟩ := small_logs
  obtain ⟨l1,l2⟩ := close_log
  simp only [binEntropy,one_div,inv_inv,log_inv]
  norm_num1 at m1 m2 m3 m4 ⊢
  constructor <;> [skip; constructor <;> [skip; constructor]] <;>
    linarith only [a,b,m1,m2,m3,m4,l1,l2,log_two_gt_d9,log_two_lt_d9]

/-- A strict lower certificate for the ratio of the translate-cost and doubling exponents. -/
theorem certified :
    (1.22668:ℝ)*(binEntropy (2*(1/144))-binEntropy (1/144)) < threshold (1/144) := by
  rw [show (2:ℝ)*(1/144)=1/72 by norm_num]
  obtain ⟨ha,hb,hc,hd⟩ := entropy_intervals
  have lp : (0.69314718:ℝ)<log 2 := by linarith only [log_two_gt_d9]
  have gain : binEntropy (1/144)/log 2 ≤ (0.041432871:ℝ)/0.69314718 := by
    exact div_le_div₀ (by norm_num) hb.le (by norm_num) lp.le
  have product := mul_le_mul (sub_le_sub_left gain 1) ha.le (by norm_num : (0:ℝ)≤0.041432866)
    (by linarith : 0≤1-binEntropy (1/144)/log 2)
  unfold threshold
  linarith only [product, ha, hd]

end Green49DyadicLogCertificate

#print axioms Green49DyadicLogCertificate.entropy_intervals
#print axioms Green49DyadicLogCertificate.certified
