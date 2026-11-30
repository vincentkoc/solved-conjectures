import Green51VacancyCalibration

/-! # Polynomially many expected holes satisfy the vacancy budget -/

open scoped Pointwise

namespace Green51GrowingOmissionLaw
open Filter Real
open scoped Topology

theorem shifted_polynomial_decay (k : ℕ) :
    Tendsto (fun n : ℕ => ((n:ℝ)+2)^k/(2:ℝ)^n) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt k (by norm_num : (1:ℝ)<2)).const_mul ((3:ℝ)^k)
  rw [mul_zero] at h
  apply squeeze_zero' _ _ h
  · exact Filter.Eventually.of_forall fun n => by positivity
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have pos : (1:ℝ)≤n := by exact_mod_cast hn
    have hp : ((n:ℝ)+2)^k ≤ (3*(n:ℝ))^k :=
      pow_le_pow_left₀ (by positivity) (by linarith) _
    rw [mul_pow] at hp
    calc _ ≤ (3^k*(n:ℝ)^k)/(2:ℝ)^n := div_le_div_of_nonneg_right hp (by positivity)
         _ = _ := by ring

theorem polynomial_decay (k : ℕ) {C : ℝ} (hc : 0≤C) (L : ℕ → ℝ)
    (lo : ∀ᶠ n in atTop, 0≤L n) (hi : ∀ᶠ n in atTop, L n≤C*((n:ℝ)+2)^k) :
    Tendsto (fun n : ℕ => (L n)^4*((n:ℝ)+2)^3/(2:ℝ)^n) atTop (𝓝 0) := by
  have h := (shifted_polynomial_decay (k*4+3)).const_mul (C^4)
  rw [mul_zero] at h
  apply squeeze_zero' (Filter.Eventually.of_forall fun n => by positivity) _ h
  filter_upwards [lo,hi] with n hl hh
  have hp := pow_le_pow_left₀ hl hh 4
  calc _ ≤ (C*((n:ℝ)+2)^k)^4*((n:ℝ)+2)^3/(2:ℝ)^n := by gcongr
       _ = _ := by rw [mul_pow,pow_add,pow_mul]; ring

end Green51GrowingOmissionLaw

#print axioms Green51GrowingOmissionLaw.shifted_polynomial_decay
#print axioms Green51GrowingOmissionLaw.polynomial_decay
