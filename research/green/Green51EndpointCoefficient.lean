import Green51FractionalWallis
import Green51ClosedRankInterval
import Green51FixedSupercriticalDensity

/-! # The endpoint coefficient in every dimension from four -/

open Real Filter Green51Hyperplane
namespace Green51CircuitBoundary

/-- The endpoint coefficient works in every dimension starting at four. -/
theorem endpoint (n : ℕ) (hn : 4 ≤ n) :
    Green51.guaranteedMaxCosetDim n (1 / 2 - √(3 / (4 * π)) / √(n : ℝ)) = n - 2 := by
  let s := (n - 1) / 3
  let k := n / 2
  have np : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have cc := Real.sq_sqrt (by positivity : 0 ≤ 3 / (4 * π))
  have nn := Real.sq_sqrt np.le
  have pi4 : 0 < 4 * π := by positivity
  apply boundary_interval hn
  · change 1 / 2 - halfLayer ((2 * s) / 2) < _
    rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    have wall := fractional_wallis s (by dsimp [s]; omega)
    have bound : 3 * (s : ℝ) + 1 ≤ n := by exact_mod_cast (show 3 * s + 1 ≤ n by dsimp [s]; omega)
    have z := mul_le_mul_of_nonneg_right bound (show 0 ≤ 4 * π * (halfLayer s)^2 by positivity)
    have sq : 3 / (4 * π) < n * (halfLayer s)^2 := (div_lt_iff₀ pi4).mpr (by nlinarith only [wall, z])
    have pos := halfLayer_pos s
    have v : √(3 / (4 * π)) < halfLayer s * √(n : ℝ) := by
      apply lt_of_pow_lt_pow_left₀ 2 (by positivity)
      rw [mul_pow, cc, nn]
      simpa only [mul_comm] using sq
    linarith [(div_lt_iff₀ (Real.sqrt_pos.mpr np)).mpr v]
  · change _ ≤ 1 / 2 - halfLayer k
    have pos := halfLayer_pos k
    have h := (lt_div_iff₀ (by positivity : 0 < √(2 * π))).mp (even_layer_strict k)
    have hp : 0 ≤ √(2 * (k : ℝ)) * halfLayer k * √(2 * π) := by positivity
    have sq := sq_lt_sq' (by linarith : -(1 : ℝ) < √(2 * (k : ℝ)) * halfLayer k * √(2 * π)) h
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at sq
    have bound : (n : ℝ) ≤ 3 * (k : ℝ) := by exact_mod_cast (show n ≤ 3 * k by dsimp [k]; omega)
    have z := mul_le_mul_of_nonneg_right bound (show 0 ≤ 4 * π * (halfLayer k)^2 by positivity)
    have small : n * (halfLayer k)^2 < 3 / (4 * π) := (lt_div_iff₀ pi4).mpr (by nlinarith only [sq, z])
    have v : halfLayer k * √(n : ℝ) < √(3 / (4 * π)) := by
      apply lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _)
      rw [mul_pow, cc, nn]
      simpa only [mul_comm] using small
    linarith [(lt_div_iff₀ (Real.sqrt_pos.mpr np)).mpr v]

theorem supercritical_closed {c : ℝ} (lower : 1 / √(2 * π) < c) (upper : c ≤ √(3 / (4 * π))) :
    ∀ᶠ n : ℕ in atTop, Green51.guaranteedMaxCosetDim n (1 / 2 - c / √(n : ℝ)) = n - 2 := by
  rcases upper.eq_or_lt with rfl|inside
  · filter_upwards [eventually_ge_atTop (4 : ℕ)] with n hn
    exact endpoint n hn
  · exact Green51CircuitMatching.supercritical_interval lower inside

end Green51CircuitBoundary
#print axioms Green51CircuitBoundary.endpoint
#print axioms Green51CircuitBoundary.supercritical_closed
