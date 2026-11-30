import HosoyaCoindexSourceFieldHeight
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Uniform discriminant and numerical estimates in the full conductor range q ≤ X. -/
namespace Arxiv.«2211.10788».CoindexDiscriminants
open Real NumberField OddHosoyaAction
noncomputable section

theorem sample_log_one {X : ℕ} (hX : 100≤X) : 1≤log X := by
  have h : (100:ℝ)≤X := by exact_mod_cast hX
  exact (le_log_iff_exp_le (by linarith)).mpr (exp_one_lt_three.le.trans (by linarith))

theorem source_discriminant_in_sample {K : Type*} [Field K] [NumberField K] [IsGalois ℚ K]
    {q : ℕ} [NeZero q] (L : Layer K q) (odd : Odd q) (ql : 1<q)
    {X : ℕ} (qx : q≤X) (hX : 100≤X) :
    log |(NumberField.discr (sourcePair L) : ℝ)| ≤ 6*(q*Nat.totient q:ℕ)*log X := by
  let N : ℝ := (q*Nat.totient q:ℕ)
  have np : 0<N := by
    dsimp [N]
    exact_mod_cast Nat.mul_pos odd.pos (Nat.totient_pos.mpr odd.pos)
  have deg : N≤(X:ℝ)^2 := by
    dsimp [N]
    exact_mod_cast (show q*Nat.totient q≤X^2 by rw [sq];exact Nat.mul_le_mul qx ((Nat.totient_le q).trans qx))
  have c : (64:ℝ)≤X := by exact_mod_cast (show 64≤X by omega)
  have bound := source_field_log_discriminant L ql odd
  change log |(NumberField.discr (sourcePair L) : ℝ)| / N ≤ 2*log (N*64) at bound
  have z : N*64≤(X:ℝ)^3 := by
    rw [pow_succ]
    exact mul_le_mul deg c (by norm_num) (sq_nonneg _)
  have eq := log_le_log (mul_pos np (by norm_num)) z
  rw [log_pow] at eq
  norm_num at eq
  have cap := (div_le_iff₀ np).mp bound
  change _≤6*N*log X
  nlinarith only [cap,mul_le_mul_of_nonneg_right eq np.le]

theorem chebyshev_numerical {x n d ψ : ℝ} (np : 0≤n) (hl : 1≤log x)
    (disc : d≤6*n*log x)
    (upper : ψ≤x+sqrt x*((log x/(2*π)+2)*d+(log x^2/(8*π)+2)*n)) :
    ψ≤x+sqrt x*(21*n*log x^2) := by
  have lp : 0≤log x := by linarith
  have a : log x/(2*π)+2≤3*log x := by
    have := div_le_self lp (by linarith [Real.pi_gt_three] : (1:ℝ)≤2*π)
    linarith
  have b : log x^2/(8*π)+2≤3*log x^2 := by
    have := div_le_self (sq_nonneg (log x)) (by linarith [Real.pi_gt_three] : (1:ℝ)≤8*π)
    nlinarith [sq_nonneg (log x-1)]
  apply upper.trans
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sqrt_nonneg _)
  have mul := (mul_le_mul_of_nonneg_left disc (by positivity : 0≤log x/(2*π)+2)).trans
    (mul_le_mul_of_nonneg_right a (by positivity : 0≤6*n*log x))
  nlinarith only [mul,mul_le_mul_of_nonneg_right b np]

#print axioms source_discriminant_in_sample
#print axioms chebyshev_numerical
end
end Arxiv.«2211.10788».CoindexDiscriminants
