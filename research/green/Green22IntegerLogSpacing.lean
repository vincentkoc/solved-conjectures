import Mathlib

/-! # Off-diagonal bounds for Dirichlet polynomials on an interval -/

namespace Green22IntegerLogSpacing

theorem log_gap {a b : ℕ} (ha : 0 < a) (hab : a < b) :
    1 / (b : ℝ) ≤ Real.log b - Real.log a := by
  have ha' : 0 < (a : ℝ) := by exact_mod_cast ha
  have hb' : 0 < (b : ℝ) := by exact_mod_cast ha.trans hab
  have hg : (a : ℝ)+1 ≤ b := by exact_mod_cast hab
  have h := Real.log_le_sub_one_of_pos (div_pos ha' hb')
  rw [Real.log_div ha'.ne' hb'.ne'] at h
  have h' : 1/(b : ℝ) ≤ 1-a/b := by
    apply (div_le_iff₀ hb').mpr
    field_simp
    linarith
  linarith

theorem separated {a b R : ℕ} (ha : 0 < a) (hb : 0 < b) (har : a ≤ R) (hbr : b ≤ R)
    (hne : a ≠ b) : 1/(R : ℝ) ≤ |Real.log a - Real.log b| := by
  rcases lt_or_gt_of_ne hne with h | h
  · have hg := log_gap ha h
    rw [abs_of_nonpos (by linarith [show 0 ≤ 1/(b : ℝ) by positivity])]
    have huv := one_div_le_one_div_of_le (show 0 < (b : ℝ) by positivity) (show (b : ℝ) ≤ R by exact_mod_cast hbr)
    linarith
  · have hg := log_gap hb h
    rw [abs_of_nonneg (by linarith [show 0 ≤ 1/(a : ℝ) by positivity])]
    exact (one_div_le_one_div_of_le (by positivity) (show (a : ℝ) ≤ R by exact_mod_cast har)).trans hg

noncomputable def phase (u t : ℝ) : ℂ := Complex.exp ((u : ℂ)*Complex.I*(t : ℂ))

@[simp] theorem norm_phase (u t : ℝ) : ‖phase u t‖ = 1 := by
  simp [phase,Complex.norm_exp,Complex.mul_re]

theorem continuous_phase (u : ℝ) : Continuous (phase u) := by unfold phase; fun_prop

theorem integral_bound {u : ℝ} (hu : u ≠ 0) (T : ℝ) :
    ‖∫ t in (0:ℝ)..T, phase u t‖ ≤ 2/|u| := by
  have hc : (u : ℂ)*Complex.I ≠ 0 := mul_ne_zero (by exact_mod_cast hu) Complex.I_ne_zero
  have hh := integral_exp_mul_complex (a := (0 : ℝ)) (b := T) hc
  unfold phase
  rw [hh,norm_div]
  have ht : ‖Complex.exp ((u : ℂ)*Complex.I*(T : ℂ))‖ = 1 := norm_phase u T
  simp only [Complex.ofReal_zero,mul_zero,Complex.exp_zero,norm_mul,Complex.norm_I,mul_one,
    Complex.norm_real,Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right (by calc
    _ ≤ _ := norm_sub_le _ _
    _ = 2 := by rw [ht, norm_one]; norm_num)
    (abs_nonneg u)

theorem integer_cross_bound {a b R : ℕ} (ha : 0 < a) (hb : 0 < b)
    (har : a ≤ R) (hbr : b ≤ R) (hne : a ≠ b) (T : ℝ) :
    ‖∫ t in (0:ℝ)..T, phase (Real.log a - Real.log b) t‖ ≤ 2*R := by
  have hr : 0 < (R : ℝ) := by exact_mod_cast ha.trans_le har
  have hs := separated ha hb har hbr hne
  have hp : 0 < |Real.log a - Real.log b| := (one_div_pos.mpr hr).trans_le hs
  apply (integral_bound (abs_pos.mp hp) T).trans
  apply (div_le_iff₀ hp).mpr
  have hh := (div_le_iff₀ hr).1 hs
  nlinarith

#print axioms integer_cross_bound
end Green22IntegerLogSpacing
