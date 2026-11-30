import ThetaHardyFrequencyPrimeCount

/-! The chosen interval contains at least a constant times the frequency radius divided by its logarithm. -/
noncomputable section
open Real Filter
namespace Arxiv.«2501.03234».ThetaHardyFrequencyPrimeLower
open ThetaHardyDampingPrimeSupply ThetaHardyFrequencyWindow ThetaHardyOrbitDisplacement ThetaHardyFrequencyPrimeCount

theorem lower {d : ℝ} (hd : 0<d) :
    ∀ᶠ t : ℝ in atTop, log 2*t^((1+d)⁻¹)/log t≤(count d t:ℝ) := by
  let a := (1+d)⁻¹
  let A := 1+(2*budget d)^a
  have B : 0<2*budget d := by linarith only [two_le d]
  have Ap : 0<A := by dsimp [A];positivity
  have less : a≤1 := ((inv_lt_one₀ (by linarith : 0<1+d)).mpr (by linarith)).le
  have L : 0<log 2 := log_pos (by norm_num)
  filter_upwards [(grows hd).eventually sharp,eventually_gt_atTop (1:ℝ),
    eventually_ge_atTop (8*A)] with t lower ht big
  have rb := radius_bounds hd ht.le
  have tp : 0<t := by linarith
  have pos : 0<(radius d t:ℝ) := (rpow_pos_of_pos tp _).trans_le rb.1
  have tg : t^a≤t := (rpow_le_rpow_of_exponent_le ht.le less).trans_eq (rpow_one t)
  have up : (radius d t:ℝ)≤A*t := rb.2.trans (mul_le_mul_of_nonneg_left tg Ap.le)
  have logs : log ((8*(radius d t):ℕ):ℝ)≤2*log t := by
    push_cast
    rw [show 2*log t=log (t^2) by simp [Real.log_pow]]
    apply log_le_log (by positivity)
    nlinarith only [up,mul_le_mul_of_nonneg_right big tp.le]
  have M := mul_le_mul_of_nonneg_left logs (Nat.cast_nonneg (count d t) (α:=ℝ))
  change 2*log 2*(radius d t:ℝ)≤(count d t:ℝ)*log ((8*(radius d t):ℕ):ℝ) at lower
  rw [div_le_iff₀ (log_pos ht)]
  linarith only [lower,M,mul_le_mul_of_nonneg_left rb.1 L.le]

#print axioms lower
end Arxiv.«2501.03234».ThetaHardyFrequencyPrimeLower
