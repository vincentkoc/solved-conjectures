import SquareRootShiftCoefficients

/-! A uniform alternating Taylor remainder at every nonnegative shift. -/

set_option pp.fullNames true

namespace PolyTime.RadicalShift

open Real Set

noncomputable def seriesPart (n : ℕ) (z : ℝ) := ∑ j ∈ Finset.range (n+1), coeff j * z^j

theorem seriesPart_succ (n : ℕ) (z : ℝ) :
    seriesPart (n+1) z = seriesPart n z + coeff (n+1) * z^(n+1) := by
  unfold seriesPart
  rw [Finset.sum_range_succ (n:=n+1)]

private theorem seriesPart_zero_shift (n : ℕ) : seriesPart n 0 = 1 := by
  induction n with
  | zero => simp [seriesPart, coeff, falling]
  | succ n ih => simp [seriesPart_succ, ih]

private theorem within_eq (n : ℕ) {z : ℝ} (hz : 0<z) :
    taylorWithinEval (fun t : ℝ => t^(1/2:ℝ)) n (uIcc 1 (1+z)) 1 (1+z) =
      seriesPart n z := by
  induction n with
  | zero => simp [seriesPart,coeff,falling]
  | succ n ih =>
    rw [taylorWithinEval_succ, ih, seriesPart_succ]
    change seriesPart n z + _ = seriesPart n z + _
    congr 1
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by linarith))
      (by fun_prop (disch := norm_num)) left_mem_uIcc, half_derivative _ (by norm_num)]
    simp only [one_rpow, mul_one, add_sub_cancel_left, smul_eq_mul, coeff,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, div_eq_mul_inv]
    ring

theorem remainder (n : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    |(1+z)^(1/2:ℝ) - seriesPart n z| ≤ |coeff (n+1)| * z^(n+1) := by
  rcases hz.eq_or_lt with e | h
  · subst z
    simp [seriesPart_zero_shift]
  have hd : ContDiffOn ℝ (n+1) (fun t : ℝ => t^(1/2:ℝ)) (uIcc 1 (1+z)) := by
    intro y hy
    have low : 1 ≤ y := by rw [uIcc_of_le (by linarith : 1 ≤ 1+z)] at hy; exact hy.1
    apply ContDiffAt.contDiffWithinAt
    fun_prop (disch := linarith)
  obtain ⟨y,hy,eqn⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (by linarith : (1:ℝ) ≠ 1+z) hd
  rw [within_eq n h] at eqn
  have hy' : 1<y := by
    rw [uIoo_of_lt (by linarith : 1<1+z)] at hy
    exact hy.1
  rw [half_derivative _ (by linarith : 0<y), add_sub_cancel_left] at eqn
  have he : (1/2:ℝ) - ↑(n+1) ≤ 0 := by push_cast; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have power := Real.rpow_le_one_of_one_le_of_nonpos hy'.le he
  rw [eqn, show falling (n+1)*y^((1/2:ℝ)-↑(n+1))*z^(n+1)/↑(n+1).factorial =
      (coeff (n+1)*z^(n+1))*y^((1/2:ℝ)-↑(n+1)) by unfold coeff; ring]
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith : 0≤y) _),
    abs_mul,abs_of_nonneg (pow_nonneg hz _)]
  exact mul_le_of_le_one_right (by positivity) power

#print axioms PolyTime.RadicalShift.remainder

end PolyTime.RadicalShift
