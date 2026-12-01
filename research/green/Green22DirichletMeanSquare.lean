import Green22IntegerLogSpacing

/-! # A finite mean-square estimate for integer logarithmic frequencies -/

open ComplexConjugate
open Green22IntegerLogSpacing

namespace Green22DirichletMeanSquare

noncomputable def polynomial (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, c n * phase (Real.log n) t

theorem phase_difference (u v t : ℝ) :
    phase u t * conj (phase v t) = phase (u-v) t := by
  simp only [phase, ← Complex.exp_conj, ← Complex.exp_add, map_mul,
    Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_sub]
  congr 1
  ring

theorem norm_square_expansion (S : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    ((‖polynomial S c t‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, (c a * conj (c b)) * phase (Real.log a - Real.log b) t := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
  simp only [polynomial, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  rw [← phase_difference]
  ring

noncomputable def kernel (a b : ℕ) (T : ℝ) : ℂ :=
  ∫ t in (0:ℝ)..T, phase (Real.log a - Real.log b) t

@[simp] theorem kernel_self (a : ℕ) (T : ℝ) : kernel a a T = T := by
  simp [kernel, phase]

theorem integrated_expansion (S : Finset ℕ) (c : ℕ → ℂ) (T : ℝ) :
    ((∫ t in (0:ℝ)..T, ‖polynomial S c t‖ ^ 2 : ℝ) : ℂ) =
      ∑ a ∈ S, ∑ b ∈ S, (c a * conj (c b)) * kernel a b T := by
  rw [← intervalIntegral.integral_ofReal]
  simp_rw [norm_square_expansion]
  have h (a b : ℕ) : Continuous (fun t => (c a * conj (c b)) * phase (Real.log a - Real.log b) t) :=
    continuous_const.mul (continuous_phase _)
  rw [intervalIntegral.integral_finsetSum (fun a _ => (continuous_finsetSum _ (fun b _ => h a b)).intervalIntegrable _ _)]
  apply Finset.sum_congr rfl
  intro a ha
  rw [intervalIntegral.integral_finsetSum (fun b _ => (h a b).intervalIntegrable _ _)]
  simp only [intervalIntegral.integral_const_mul, kernel]

theorem mean_square_error (S : Finset ℕ) (c : ℕ → ℂ) {R : ℕ}
    (hs : ∀ a ∈ S, 0 < a ∧ a ≤ R) (hc : ∀ a ∈ S, ‖c a‖ ≤ 1) (T : ℝ) :
    |(∫ t in (0:ℝ)..T, ‖polynomial S c t‖ ^ 2) - T * ∑ a ∈ S, ‖c a‖ ^ 2| ≤
      2 * R * (S.card : ℝ)^2 := by
  classical
  let d (a b : ℕ) : ℂ := if b = a then (c a * conj (c a)) * (T : ℂ) else 0
  have hd : ∑ a ∈ S, ∑ b ∈ S, d a b = ((T * ∑ a ∈ S, ‖c a‖ ^ 2 : ℝ) : ℂ) := by
    simp only [d, Finset.sum_ite_eq', Finset.sum_congr rfl (fun a ha => if_pos ha),
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_mul, Complex.ofReal_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a ha
    simp [mul_comm]
  have he (a : ℕ) (ha : a ∈ S) (b : ℕ) (hb : b ∈ S) :
      ‖(c a * conj (c b)) * kernel a b T - d a b‖ ≤ 2 * R := by
    by_cases eq : b = a
    · subst b
      simp [d]
    · simp only [d, if_neg eq, sub_zero, norm_mul, RCLike.norm_conj]
      have hker := integer_cross_bound (hs a ha).1 (hs b hb).1 (hs a ha).2 (hs b hb).2 (Ne.symm eq) T
      exact (mul_le_mul_of_nonneg_right (mul_le_one₀ (hc a ha) (norm_nonneg _) (hc b hb))
        (norm_nonneg _)).trans (by simpa [kernel] using hker)
  have hn (z : ℝ) : |z| = ‖(z : ℂ)‖ := by simp
  rw [hn, Complex.ofReal_sub, integrated_expansion, ← hd, ← Finset.sum_sub_distrib]
  simp_rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a ∈ S, ‖∑ b ∈ S, ((c a * conj (c b)) * kernel a b T - d a b)‖ := norm_sum_le _ _
    _ ≤ ∑ a ∈ S, ∑ b ∈ S, (2 * R : ℝ) := by
      apply Finset.sum_le_sum
      intro a ha
      exact (norm_sum_le _ _).trans (Finset.sum_le_sum (he a ha))
    _ = _ := by simp; ring

#print axioms mean_square_error
end Green22DirichletMeanSquare
