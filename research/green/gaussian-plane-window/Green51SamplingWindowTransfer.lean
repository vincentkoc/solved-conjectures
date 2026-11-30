import Green51SamplingLogWindow

/-! # A Gaussian-scale perturbation of the Bernoulli sampling probability -/

open scoped Pointwise

namespace Green51GaussianPlaneWindow
open Filter Real Green51GrowingOmissionLaw
open scoped Topology

theorem scaled_log_remainder (p : ℕ → Set.Icc (0:ℝ) 1) {y : ℝ}
    (window : Tendsto (fun n => sqrt (dimension n)*(pairs n*(p n:ℝ)^2-threshold n)) atTop (𝓝 y)) :
    Tendsto (fun n => sqrt (dimension n)*pairs n*(log (1-(p n:ℝ)^2)+(p n:ℝ)^2)) atTop (𝓝 0) := by
  have decay : Tendsto (fun n : ℕ => 4*(dimension n)^3/(2:ℝ)^n) atTop (𝓝 0) := by
    simpa [dimension,mul_div_assoc] using (shifted_polynomial_decay 3).const_mul (4:ℝ)
  apply squeeze_zero_norm' _ decay
  filter_upwards [eventual_cell_scale p window] with n h
  have d : 1≤ dimension n := by unfold dimension;linarith [Nat.cast_nonneg (α:=ℝ) n]
  have sd : sqrt (dimension n)≤ dimension n := by
    have one : 1 ≤ sqrt (dimension n) := by simpa using sqrt_le_sqrt d
    nlinarith [sq_sqrt (zero_le_one.trans d),mul_nonneg (sqrt_nonneg (dimension n)) (sub_nonneg.mpr one)]
  have power := pow_le_pow_left₀ (sq_nonneg (p n:ℝ)) h.1 2
  have cell := log_cell_error (sq_nonneg (p n:ℝ)) h.2
  rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (mul_nonneg (sqrt_nonneg _) (pairs_pos n).le)]
  calc
    _ ≤ dimension n*pairs n*(2*(dimension n/(2:ℝ)^n)^2) :=
      mul_le_mul (mul_le_mul_of_nonneg_right sd (pairs_pos n).le)
        (cell.trans (by linarith)) (abs_nonneg _) (mul_nonneg (by linarith) (pairs_pos n).le)
    _ = _ := by unfold pairs;field_simp <;> ring

theorem vacancy_window (p : ℕ → Set.Icc (0:ℝ) 1) {y : ℝ}
    (window : Tendsto (fun n => sqrt (dimension n)*(pairs n*(p n:ℝ)^2-threshold n)) atTop (𝓝 y)) :
    Tendsto (fun n => (hole_mean n (p n)-dimension n)/sqrt (dimension n)) atTop (𝓝 (-y)) := by
  let z (n : ℕ) := threshold n+pairs n*log (1-(p n:ℝ)^2)
  have loglim : Tendsto (fun n => sqrt (dimension n)*z n) atTop (𝓝 (-y)) := by
    have h := window.neg.add (scaled_log_remainder p window)
    rw [add_zero] at h
    apply h.congr'
    exact Filter.Eventually.of_forall fun n => by dsimp [z];ring
  apply (exponential_scale loglim).congr'
  filter_upwards [eventual_cell_scale p window] with n h
  have dp : 0< dimension n := by unfold dimension;positivity
  have sp := (sqrt_pos.mpr dp).ne'
  rw [logarithmic_identity h.2]
  dsimp [z]
  apply (eq_div_iff sp).mpr
  calc
    _ = (sqrt (dimension n))^2*(exp (threshold n+pairs n*log (1-(p n:ℝ)^2))-1) := by ring
    _ = _ := by rw [sq_sqrt dp.le];ring

end Green51GaussianPlaneWindow

#print axioms Green51GaussianPlaneWindow.scaled_log_remainder
#print axioms Green51GaussianPlaneWindow.vacancy_window
