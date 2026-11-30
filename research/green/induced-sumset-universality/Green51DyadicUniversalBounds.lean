import Green51LogOrderInducedGraphs
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # Explicit constants for the nearest power-of-two sample size -/

open scoped Pointwise

open Real Filter Topology
namespace Green51InducedSumsetUniversality
open scoped Classical

theorem sixth_rate : -(1/6:ℝ)*log (4/11)<log 2/4 := by
  have h := log_lt_log (by norm_num : (0:ℝ)<(11/4:ℝ)^2) (by norm_num : (11/4:ℝ)^2<(2:ℝ)^3)
  rw [log_pow,log_pow,show (11/4:ℝ)=(4/11:ℝ)⁻¹ by norm_num,log_inv] at h
  norm_num at h
  linarith only [h]

theorem common_probabilities {lam : ℝ} (lo : 1/2≤lam) (hi : lam≤1) :
    4/11<1-exp (-lam) ∧ 4/11<exp (-lam) := by
  have s : (11/7:ℝ)<exp (1/2) := by
    by_contra! h
    have z := pow_le_pow_left₀ (exp_pos _).le h 2
    rw [square_exp,show (2:ℝ)*(1/2)=1 by norm_num] at z
    linarith only [z,exp_one_gt_d9]
  have lower : exp (-lam)≤(exp (1/2))⁻¹ := by rw [←exp_neg];exact exp_le_exp.mpr (by linarith only [lo])
  have a : (exp (1/2))⁻¹<7/11 := by
    rw [inv_eq_one_div,div_lt_iff₀ (exp_pos _)];linarith only [s]
  have upper : (exp 1)⁻¹≤exp (-lam) := by rw [←exp_neg];exact exp_le_exp.mpr (by linarith only [hi])
  have b : 4/11<(exp 1)⁻¹ := by rw [inv_eq_one_div,lt_div_iff₀ (exp_pos _)];linarith only [exp_one_lt_d9]
  exact ⟨by linarith only [lower,a],b.trans_le upper⟩

theorem one_sixth (d s : ℕ→ℕ) (gd : Tendsto d atTop atTop) (gs : Tendsto s atTop atTop)
    (room : ∀ᶠ k in atTop,s k≤2^(d k)) {lam : ℝ} (lo : 1/2≤lam) (hi : lam≤1)
    (mass : Tendsto (fun k => (s k:ℝ)^2/(2*(2:ℝ)^(d k))) atTop (𝓝 lam)) :
    Tendsto (fun k => ((universal_failures (d k) (s k) (d k/6)).card:ℝ)/
      ((2^(d k)).choose (s k):ℝ)) atTop (𝓝 0) := by
  have probabilities := common_probabilities lo hi
  apply original d s _ gd gs room (by linarith only [lo]) mass (by norm_num : (0:ℝ)<4/11)
    probabilities.1 probabilities.2 (by norm_num : (0:ℝ)≤1/6) sixth_rate
  apply Eventually.of_forall;intro k
  have h : ((d k/6:ℕ):ℝ)*6≤(d k:ℝ) := by exact_mod_cast Nat.div_mul_le_self (d k) 6
  linarith only [h]

end Green51InducedSumsetUniversality

#print axioms Green51InducedSumsetUniversality.sixth_rate
#print axioms Green51InducedSumsetUniversality.common_probabilities
#print axioms Green51InducedSumsetUniversality.one_sixth
