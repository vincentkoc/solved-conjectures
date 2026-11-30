import Green51LogCountTightness

/-! # Logarithmic flat-count errors for polynomial vacancy means -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Filter Real Green51GrowingOmissionLaw Green51FixedCodimensionFlats Green51GaussianPlaneWindow
open scoped Topology

theorem collision_budget (n : ℕ) (p : Set.Icc (0:ℝ) 1) (live : 1≤ hole_mean n p) :
    (hole_mean n p*(1-vacancy n p)+(hole_mean n p)^2)/(2:ℝ)^(n+2)≤2*budget n p := by
  let m := hole_mean n p
  have m1 : 1≤ m := live
  have m2 : m≤ m^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr m1) (zero_le_one.trans m1)]
  have m4 : m^2≤ m^4 := by nlinarith [mul_nonneg (sub_nonneg.mpr (m1.trans m2)) (sq_nonneg m)]
  have fac : 1≤((n:ℝ)+2)^3 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α:=ℝ) n])
  have q := (Green51GaussianPlaneWindow.mark n p).2.1
  change 0≤ vacancy n p at q
  change (m*(1-vacancy n p)+m^2)/(2:ℝ)^(n+2)≤2*(m^4*((n:ℝ)+2)^3/(2:ℝ)^n)
  rw [←mul_div_assoc]
  have up := mul_le_mul_of_nonneg_left fac (pow_nonneg (zero_le_one.trans m1) 4)
  apply div_le_div₀ (by positivity : 0≤2*(m^4*((n:ℝ)+2)^3)) _ (by positivity)
    (by rw [pow_add];nlinarith [show (0:ℝ)≤2^n by positivity])
  nlinarith [mul_nonneg (zero_le_one.trans m1) q]

theorem polynomial_error {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) (t : ℕ → ℝ)
    (grow : Tendsto t atTop atTop) (live : ∀ᶠ n : ℕ in atTop,1≤ hole_mean n (p n))
    (j : ℕ) {C : ℝ} (hc : 0≤ C)
    (cap : ∀ᶠ n : ℕ in atTop,hole_mean n (p n)≤ C*((n:ℝ)+2)^j) :
    Tendsto (fun n => failure n r (p n) (t n)) atTop (𝓝 0) := by
  have tiny := polynomial_decay j hc (fun n => hole_mean n (p n)) (live.mono fun _ h => zero_le_one.trans h) cap
  change Tendsto (fun n => budget n (p n)) atTop (𝓝 0) at tiny
  apply vanishing_error hr p t grow live tiny
  have h := (tiny.const_mul 2).add ((continuous_sqrt.continuousAt.tendsto.comp tiny).const_mul 32)
  rw [sqrt_zero,mul_zero,mul_zero,zero_add] at h
  apply squeeze_zero' _ _ h
  · filter_upwards [live] with n hn
    unfold transferError
    have q := (Green51GaussianPlaneWindow.mark n (p n)).2.2
    change vacancy n (p n)≤1 at q
    exact add_nonneg (div_nonneg (add_nonneg (mul_nonneg (zero_le_one.trans hn) (sub_nonneg.mpr q)) (sq_nonneg _)) (by positivity)) (mul_nonneg (by norm_num) (sqrt_nonneg _))
  · filter_upwards [live] with n hn
    exact add_le_add (collision_budget n _ hn) le_rfl

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.collision_budget
#print axioms Green51FlatMultiplicityLaw.polynomial_error
