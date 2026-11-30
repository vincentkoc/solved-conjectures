import Green39CountingAffineCovers

/-! # The power saving in a logarithmically growing catalogue -/

open Filter Topology Real
open scoped Classical

namespace Green39AffineEntropy

theorem dominates {a : ℝ} (half : a<1/2) :
    ∀ᶠ z : ℝ in atTop, 288*exp 2*z^4 ≤ exp ((1-2*a)*z) := by
  let b := 1-2*a
  have bp : 0<b := by dsimp [b];linarith
  have decay := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (4:ℕ) b bp
  simp only [rpow_natCast] at decay
  have target : (0:ℝ)<1/(288*exp 2) := by positivity
  filter_upwards [decay.eventually_lt_const target] with z hz
  rw [neg_mul,exp_neg] at hz
  have bound : z^4/exp (b*z) ≤ 1/(288*exp 2) := by simpa only [div_eq_mul_inv] using hz.le
  have cross := (div_le_div_iff₀ (exp_pos _) (by positivity)).mp bound
  dsimp [b] at cross
  linarith only [cross]

theorem entropy_bound {z a c : ℝ} (one : 1≤z) (cp : 0<c) (budget : c≤a*z)
    (half : a<1/2) (dom : 288*exp 2*z^4 ≤ exp ((1-2*a)*z)) :
    8*c*z - exp (-c-1)^2*exp z/(32*c^2) ≤ -z := by
  have zp := zero_lt_one.trans_le one
  have cz : c≤z := by nlinarith [mul_le_mul_of_nonneg_right (show a≤1 by linarith) zp.le]
  have expgap : exp ((1-2*a)*z) ≤ exp 2 * (exp (-c-1)^2*exp z) := by
    rw [←exp_nat_mul,←exp_add,←exp_add]
    apply exp_le_exp.mpr
    push_cast
    linarith only [budget]
  have four : 288*z^4 ≤ exp (-c-1)^2*exp z := by
    have both := dom.trans expgap
    apply (mul_le_mul_iff_right₀ (exp_pos 2)).mp
    linarith only [both]
  have sq : c^2≤z^2 := by gcongr
  have per : 9*z^2 ≤ exp (-c-1)^2*exp z/(32*c^2) := by
    apply (le_div_iff₀ (by positivity)).mpr
    nlinarith only [four,mul_le_mul_of_nonneg_left sq (sq_nonneg z)]
  nlinarith only [per,mul_le_mul_of_nonneg_right cz zp.le,mul_nonneg (sub_nonneg.mpr one) zp.le]

#print axioms dominates
#print axioms entropy_bound

end Green39AffineEntropy
