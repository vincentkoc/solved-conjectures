import FormalConjectures.Wikipedia.MultivariableMahlerMeasure
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-! Character orthogonality in the two parameter domains used by the Mahler integrals. -/

open MeasureTheory Finset Complex MvPolynomial

namespace MultivariableMahlerMeasure.Quantitative

noncomputable def tone (s : ℤ) (t : ℝ) : ℂ :=
  Complex.exp ((s:ℂ)*(2*Real.pi*I)*(t:ℂ))

noncomputable def wave {n : ℕ} (s : Fin n → ℤ) (θ : Fin n → ℝ) : ℂ :=
  ∏ j, tone (s j) (θ j)

theorem tone_integral (s : ℤ) :
    (∫ t in Set.Icc (0:ℝ) 1, tone s t) = if s=0 then 1 else 0 := by
  by_cases hs : s=0
  · subst s; simp [tone]
  rw [if_neg hs, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  unfold tone
  have sc : (s:ℂ) ≠ 0 := by exact_mod_cast hs
  have pc : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hc : (s:ℂ)*(2*Real.pi*I) ≠ 0 :=
    mul_ne_zero sc (mul_ne_zero (mul_ne_zero (by norm_num) pc) I_ne_zero)
  rw [integral_exp_mul_complex hc]
  simp [Complex.exp_int_mul_two_pi_mul_I]

theorem wave_integral {n : ℕ} (s : Fin n → ℤ) :
    (∫ θ in Set.Icc (0:Fin n → ℝ) 1, wave s θ) = if s=0 then 1 else 0 := by
  classical
  unfold wave
  rw [← Set.pi_univ_Icc, volume_pi, Measure.restrict_pi_pi, integral_fintype_prod_eq_prod]
  simp_rw [Pi.zero_apply, Pi.one_apply, tone_integral]
  by_cases hs : s=0
  · simp [hs]
  rw [if_neg hs]
  obtain ⟨j,hj⟩ : ∃ j, s j ≠ 0 := by
    by_contra! h; exact hs (funext h)
  exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

theorem wave_line {n : ℕ} (s r : Fin n → ℤ) (t : ℝ) :
    wave s (fun j => (r j:ℝ)*t) = tone (∑ j, s j*r j) t := by
  unfold wave tone
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  simp_rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem wave_transfer {n B : ℕ} (r : Fin n → ℤ) (hr : HasNoShortRelation B r)
    (s : Fin n → ℤ) (hs : ∀ j, |s j| ≤ (B:ℤ)) :
    (∫ t in Set.Icc (0:ℝ) 1, wave s (fun j => (r j:ℝ)*t)) =
      ∫ θ in Set.Icc (0:Fin n → ℝ) 1, wave s θ := by
  simp_rw [wave_line]
  rw [tone_integral,wave_integral]
  by_cases h : s = 0
  · simp [h]
  rw [if_neg h,if_neg]
  intro e
  obtain ⟨j,hj⟩ := hr s h e
  exact (not_lt_of_ge (hs j)) hj

#print axioms MultivariableMahlerMeasure.Quantitative.tone_integral
#print axioms MultivariableMahlerMeasure.Quantitative.wave_transfer

end MultivariableMahlerMeasure.Quantitative
