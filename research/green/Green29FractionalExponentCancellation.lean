import Green29ApproximateCartesianPowers
import Green29TensorExponentComparison

/-! Polynomial loss in fractional cover rounding does not affect the root exponent. -/

namespace Green29FractionalExponentCancellation

open Green29ApproximateCartesianPowers

theorem sharpen {K C c a b : ℝ} (hK : 1 ≤ K) (hC : 0 < C) (hc : 0 < c)
    (ha : 0 < a) (hb : 0 ≤ b) (m : ℕ)
    (bound : ∀ d : ℕ, 1 ≤ d → C*a^d ≤ (budget K m d : ℝ)^c*b^d) :
    a ≤ K^c*b := by
  let M : ℝ := 2*((m:ℝ)+1)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hKm : 0 ≤ K := by linarith
  apply Green29TensorExponentComparison.cancel (M := M^c) hC ha
    (mul_nonneg (Real.rpow_nonneg hKm _) hb) ⌈c⌉₊
  intro d hd
  have dn : (1:ℝ) ≤ d := by exact_mod_cast hd
  have cmp := Real.rpow_le_rpow (by positivity : 0 ≤ (budget K m d : ℝ)) (growth hK m hd) hc.le
  have pr : (K^d)^c = (K^c)^d := by
    rw [← Real.rpow_natCast_mul hKm,mul_comm,Real.rpow_mul_natCast hKm]
  have pp : (d:ℝ)^c ≤ (d:ℝ)^⌈c⌉₊ := by
    simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le dn (Nat.le_ceil c)
  calc
    C*a^d ≤ (budget K m d : ℝ)^c*b^d := bound d hd
    _ ≤ (M*(d:ℝ)*K^d)^c*b^d := mul_le_mul_of_nonneg_right cmp (pow_nonneg hb _)
    _ = M^c*(d:ℝ)^c*(K^c)^d*b^d := by
      rw [Real.mul_rpow (mul_nonneg hM (by positivity)) (pow_nonneg hKm _),
        Real.mul_rpow hM (by positivity),pr]
    _ ≤ M^c*(d:ℝ)^⌈c⌉₊*(K^c)^d*b^d := by gcongr
    _ = M^c*(d:ℝ)^⌈c⌉₊*(K^c*b)^d := by rw [mul_pow]; ring

end Green29FractionalExponentCancellation

#print axioms Green29FractionalExponentCancellation.sharpen
