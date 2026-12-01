import Green22DirichletMeanSquare
import Green22DivisorOverlap

/-! # Simultaneous shifts of a multiplicatively weighted Dirichlet polynomial -/

open Green22IntegerLogSpacing Green22DirichletMeanSquare Green22DivisorOverlap

namespace Green22DirichletShifts

noncomputable def multiplier (c : ℕ → ℂ) (y : ℕ) (t : ℝ) : ℂ := c y * phase (Real.log y) t

theorem scale_polynomial (U : Finset ℕ) (c : ℕ → ℂ) {y : ℕ} (hy : 0 < y)
    (hu : ∀ n ∈ U, 0 < n) (hm : ∀ n ∈ U, c (y*n) = c y * c n) (t : ℝ) :
    polynomial (U.map (scale y hy)) c t = multiplier c y t * polynomial U c t := by
  simp only [polynomial, Finset.sum_map, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n hn
  change c (y*n) * phase (Real.log (↑(y*n) : ℝ)) t = _
  rw [hm n hn, Nat.cast_mul, Real.log_mul (by positivity) (by positivity [hu n hn])]
  simp only [phase, multiplier, Complex.ofReal_add, add_mul, Complex.exp_add]
  ring

theorem split_polynomial {U S : Finset ℕ} (h : U ⊆ S) (c : ℕ → ℂ) (t : ℝ) :
    polynomial (S \ U) c t + polynomial U c t = polynomial S c t := Finset.sum_sdiff h

theorem continuous_polynomial (S : Finset ℕ) (c : ℕ → ℂ) : Continuous (polynomial S c) :=
  continuous_finsetSum _ (fun n _ => continuous_const.mul (continuous_phase _))

theorem shift_cost {U S : Finset ℕ} (h : U ⊆ S) (c : ℕ → ℂ) {y : ℕ} (hy : 0 < y)
    (hk : U.map (scale y hy) ⊆ S) (hu : ∀ n ∈ U, 0 < n)
    (hm : ∀ n ∈ U, c (y*n) = c y * c n) (hc : ‖c y‖ = 1) (t : ℝ) :
    ‖multiplier c y t - 1‖^2 * ‖polynomial S c t‖^2 ≤
      2*‖polynomial (S \ U) c t‖^2 + 2*‖polynomial (S \ U.map (scale y hy)) c t‖^2 := by
  let z := multiplier c y t
  have hz : ‖z‖ = 1 := by simp [z, multiplier, hc]
  have hshift := scale_polynomial U c hy hu hm t
  change polynomial _ c t = z * polynomial U c t at hshift
  have hu' := split_polynomial h c t
  have hk' := split_polynomial hk c t
  have he : (z-1) * polynomial S c t =
      z * polynomial (S \ U) c t - polynomial (S \ U.map (scale y hy)) c t := by
    linear_combination z * hu'.symm + hk' - hshift
  have hn := norm_sub_le (z * polynomial (S \ U) c t) (polynomial (S \ U.map (scale y hy)) c t)
  rw [← he, norm_mul, norm_mul, hz, one_mul] at hn
  change ‖z - 1‖ ^ 2 * _ ≤ _
  rw [← mul_pow]
  have hs := pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hn 2
  nlinarith [sq_nonneg (‖polynomial (S \ U) c t‖ - ‖polynomial (S \ U.map (scale y hy)) c t‖)]

theorem energy_error {R : ℕ} (S : Finset ℕ) (c : ℕ → ℂ)
    (hs : ∀ n ∈ S, 0 < n ∧ n ≤ R) (hc : ∀ n ∈ S, ‖c n‖ = 1) (T : ℝ) :
    |(∫ t in (0:ℝ)..T, ‖polynomial S c t‖ ^ 2) - T * S.card| ≤
      2 * R * (S.card : ℝ)^2 := by
  have he := mean_square_error S c hs (fun n hn => (hc n hn).le) T
  simpa [Finset.sum_congr rfl (fun n hn => congrArg (· ^ 2) (hc n hn))] using he

#print axioms shift_cost
#print axioms energy_error
end Green22DirichletShifts
