import Green51ContractedDensityInterval
import Green51DoubleLogWidth
import Green51ShiftedCriticalDensity

/-! # Exact codimension two below half density for logarithmic shifts of coefficient less than two -/

open Green53ParityThreshold Green51NearThreshold
namespace Green51CircuitContraction
open Green51GirthFrame Green51Hyperplane Filter Real

/-- The exact guarantee throughout the finite binomial interval for the explicit width. -/
theorem width_interval {n : ℕ} (hn : 16 ≤ n) {α : ℝ}
    (lower : threshold (n - width n - 1) < α) (upper : α ≤ threshold n) :
    Green51.guaranteedMaxCosetDim n α = n - 2 := by
  let s := (n - width n - 1) / 2
  have lt := width_lt hn
  apply Green51CircuitContraction.exact_interval s n (width n) (by omega) (by dsimp [s]; omega) (width_room hn) _ upper
  simpa [s, threshold, Nat.mul_div_cancel_left _ (by decide : 0 < 2)] using lower

/-- The finite width also controls the square-root density in both parities of the ambient dimension. -/
theorem shifted_value {n : ℕ} (hn : 16 ≤ n) {x : ℝ}
    (low : ((n - width n : ℕ) : ℝ) ≤ x) (high : x ≤ 2 * ((n / 2 : ℕ) : ℝ)) :
    Green51.guaranteedMaxCosetDim n (1 / 2 - (1 / √(2 * π)) / √x) = n - 2 := by
  let m := n - width n
  have lt := width_lt hn
  have mp : 0 < m := by dsimp [m]; omega
  have xp : 0 < x := lt_of_lt_of_le (by exact_mod_cast mp) low
  have lower := Green51CriticalWindow.past_odd_layer ((m - 1) / 2) m (by omega)
  have invLower : (1 / √(2 * π)) / √x ≤ (1 / √(2 * π)) / √(m : ℝ) :=
    div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr (by exact_mod_cast mp)) (Real.sqrt_le_sqrt low)
  have upper : halfLayer (n / 2) < (1 / √(2 * π)) / √x := by
    apply (lt_div_iff₀ (Real.sqrt_pos.mpr xp)).mpr
    calc
      halfLayer (n / 2) * √x ≤ √(2 * ((n / 2 : ℕ) : ℝ)) * halfLayer (n / 2) := by
        rw [mul_comm]; exact mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt high) (halfLayer_pos _).le
      _ < _ := even_layer_strict (n / 2)
  apply width_interval hn
  · change 1 / 2 - halfLayer ((m - 1) / 2) < _
    linarith
  · change _ ≤ 1 / 2 - halfLayer (n / 2)
    linarith

/-- Every fixed multiple strictly below twice the base-two logarithm fits inside the allowance eventually. -/
theorem width_eventually {c : ℝ} (hc : 0 < c) (small : c < 2) :
    ∀ᶠ n : ℕ in atTop, c * logb 2 n ≤ width n := by
  let b := (c + 4) / 6
  have bp : 0 < b := by dsimp [b]; linarith
  have b1 : b < 1 := by dsimp [b]; linarith
  have top : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [Green51GirthFrame.log_width_eventually bp b1, top.eventually_ge_atTop (30 / (2 - c))] with n old enough
  have h := (div_le_iff₀ (by linarith : 0 < 2 - c)).mp enough
  have diff : 3 * logWidth n ≤ width n + Nat.log 2 n + 15 := by
    unfold logWidth width; omega
  have diffR : 3 * (logWidth n : ℝ) ≤ (width n : ℝ) + (Nat.log 2 n : ℝ) + 15 := by exact_mod_cast diff
  have kn : ((Nat.log 2 n : ℕ) : ℝ) ≤ logb 2 n := by simpa using Real.natLog_le_logb n 2
  dsimp [b] at old
  nlinarith

/-- At every fixed logarithmic shift with coefficient between zero and two, the guarantee is exactly n minus two. -/
theorem logarithmic_shift {c : ℝ} (hc : 0 < c) (small : c < 2) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n
      (1 / 2 - (1 / √(2 * π)) / √((n : ℝ) - c * logb 2 n)) = n - 2 := by
  have top : Tendsto (fun n : ℕ => logb 2 n) atTop atTop :=
    (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [width_eventually hc small, top.eventually_ge_atTop (1 / c), eventually_ge_atTop (16 : ℕ)] with n allow lg hn
  have start : 1 ≤ c * logb 2 n := by simpa [mul_comm] using (div_le_iff₀ hc).mp lg
  apply shifted_value hn
  · rw [Nat.cast_sub (width_lt hn).le]; linarith
  · have bound : (n : ℝ) ≤ 2 * ((n / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show n ≤ 2 * (n / 2) + 1 by omega)
    linarith

end Green51CircuitContraction
#print axioms Green51CircuitContraction.width_interval
#print axioms Green51CircuitContraction.shifted_value
#print axioms Green51CircuitContraction.width_eventually
#print axioms Green51CircuitContraction.logarithmic_shift
