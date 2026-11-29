import Green51ThirdDimensionInterval
import Green51CriticalWindow

/-! # Exact codimension at fixed square-root coefficients -/

open Green53ParityThreshold Green51NearThreshold
namespace Green51CircuitMatching
open Green51Hyperplane Filter Real

theorem shifted_value {n : ℕ} (hn : 2 ≤ n) {x : ℝ}
    (low : 2 * ((n / 3 : ℕ) : ℝ) + 1 ≤ x) (high : x ≤ 2 * ((n / 2 : ℕ) : ℝ)) :
    Green51.guaranteedMaxCosetDim n (1 / 2 - (1 / √(2 * π)) / √x) = n - 2 := by
  let m := 2 * (n / 3) + 1
  have mp : 0 < m := by dsimp [m]; omega
  have small : (m : ℝ) ≤ x := by simpa [m] using low
  have xp : 0 < x := lt_of_lt_of_le (by exact_mod_cast mp) small
  have layer := Green51CriticalWindow.past_odd_layer (n / 3) m le_rfl
  have inv : (1 / √(2 * π)) / √x ≤ (1 / √(2 * π)) / √(m : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by exact_mod_cast mp)) (Real.sqrt_le_sqrt small)
  have upper : halfLayer (n / 2) < (1 / √(2 * π)) / √x := by
    apply (lt_div_iff₀ (Real.sqrt_pos.mpr xp)).mpr
    calc
      halfLayer (n / 2) * √x ≤ √(2 * ((n / 2 : ℕ) : ℝ)) * halfLayer (n / 2) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt high) (halfLayer_pos _).le
      _ < _ := even_layer_strict (n / 2)
  apply thirds_interval hn
  · simp only [threshold, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    linarith
  · change _ ≤ 1 / 2 - halfLayer (n / 2)
    linarith

theorem fractional_shift {b : ℝ} (low : 2 / 3 < b) (high : b < 1) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1 / 2 - (1 / √(2 * π)) / √(b * n)) = n - 2 := by
  have top : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [top.eventually_ge_atTop (1 / (b - 2 / 3)), top.eventually_ge_atTop (1 / (1 - b)),
    eventually_ge_atTop (2 : ℕ)] with n larger smaller hn
  apply shifted_value hn
  · have bound : 3 * ((n / 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 3 * (n / 3) ≤ n by omega)
    have margin := (div_le_iff₀ (by linarith : 0 < b - 2 / 3)).mp larger
    nlinarith
  · have bound : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
    have margin := (div_le_iff₀ (by linarith : 0 < 1 - b)).mp smaller
    nlinarith

/-- Every fixed coefficient strictly between the critical value and its √(3/2) multiple. -/
theorem fixed_coefficient {c : ℝ} (hc : 0 < c) (lower : 1 < 2 * π * c^2) (upper : 4 * π * c^2 < 3) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1 / 2 - c / √(n : ℝ)) = n - 2 := by
  let b := 1 / (2 * π * c^2)
  have pos : 0 < 2 * π * c^2 := by positivity
  have low : 2 / 3 < b := (lt_div_iff₀ pos).mpr (by linarith)
  have high : b < 1 := (div_lt_iff₀ pos).mpr (by linarith)
  have root : √b = 1 / (√(2 * π) * c) := by
    dsimp [b]
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one, Real.sqrt_mul (by positivity), Real.sqrt_sq hc.le]
  filter_upwards [fractional_shift low high, eventually_ge_atTop (1 : ℕ)] with n exactValue hn
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have sp : 0 < √(2 * π) := by positivity
  have bp : 0 ≤ b := by dsimp [b]; positivity
  have eq : (1 / √(2 * π)) / √(b * n) = c / √(n : ℝ) := by
    rw [Real.sqrt_mul bp, root]
    field_simp
  rwa [eq] at exactValue

theorem supercritical_interval {c : ℝ} (lower : 1 / √(2 * π) < c) (upper : c < √(3 / (4 * π))) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1 / 2 - c / √(n : ℝ)) = n - 2 := by
  have sp : 0 < √(2 * π) := by positivity
  have cp : 0 < c := lt_trans (by positivity) lower
  apply fixed_coefficient cp
  · have m := (div_lt_iff₀ sp).mp lower
    have q := sq_lt_sq' (by nlinarith : -(c * √(2 * π)) < 1) m
    rw [mul_pow, Real.sq_sqrt (by positivity)] at q
    nlinarith
  · have q := sq_lt_sq' (by linarith [Real.sqrt_nonneg (3 / (4 * π))] : -√(3 / (4 * π)) < c) upper
    rw [Real.sq_sqrt (by positivity)] at q
    linarith [(lt_div_iff₀ (by positivity : 0 < 4 * π)).mp q]

theorem three_sevenths :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1 / 2 - (3 / 7) / √(n : ℝ)) = n - 2 :=
  fixed_coefficient (by norm_num) (by nlinarith [Real.pi_gt_three]) (by nlinarith [Real.pi_lt_four])

theorem logarithmic_shift {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n
      (1 / 2 - (1 / √(2 * π)) / √((n : ℝ) - c * logb 2 n)) = n - 2 := by
  have top : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  have sublinear := (Real.isLittleO_logb_id_atTop (b := 2)).bound (show 0 < 1 / (4 * c) by positivity)
  filter_upwards [top.eventually_ge_atTop (1 / c), tendsto_natCast_atTop_atTop.eventually sublinear,
    eventually_ge_atTop (12 : ℕ)] with n lg small hn
  have start : 1 ≤ c * logb 2 n := by simpa [mul_comm] using (div_le_iff₀ hc).mp lg
  change ‖logb 2 (n : ℝ)‖ ≤ (1 / (4 * c))*‖(n : ℝ)‖ at small
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n)] at small
  have margin := (le_abs_self _).trans small
  have scaled := mul_le_mul_of_nonneg_left margin hc.le
  have cancel : c * ((1 / (4 * c)) * (n : ℝ)) = n / 4 := by field_simp
  rw [cancel] at scaled
  apply shifted_value (by omega)
  · have d : 3 * ((n / 3 : ℕ) : ℝ) ≤ n := by exact_mod_cast (show 3 * (n / 3) ≤ n by omega)
    have r : (12 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  · have d : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
    linarith

end Green51CircuitMatching
#print axioms Green51CircuitMatching.shifted_value
#print axioms Green51CircuitMatching.fractional_shift
#print axioms Green51CircuitMatching.fixed_coefficient
#print axioms Green51CircuitMatching.supercritical_interval
#print axioms Green51CircuitMatching.three_sevenths
#print axioms Green51CircuitMatching.logarithmic_shift
