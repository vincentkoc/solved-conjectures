import Mathlib

/-! # Explicit exponential rates for the adaptive edge-query estimate -/

open Real

namespace Green91QueryTailConstants

noncomputable def scale (η : ℝ) := min 1 (η/20)
noncomputable def tilt (η : ℝ) := η/(8*(1+η))

theorem scale_pos {η : ℝ} (h : 0 < η) : 0 < scale η := lt_min (by norm_num) (by positivity)
theorem tilt_pos {η : ℝ} (h : 0 < η) : 0 < tilt η := by unfold tilt; positivity

theorem conditional_rate {η : ℝ} (hη : 0 < η) :
    (exp (2*tilt η)-1)/2*(1/2+8*scale η+2*(scale η)^2) - tilt η*(1/2+η)
      ≤ -(tilt η*η/4) := by
  let t := tilt η
  let c := scale η
  change (exp (2*t)-1)/2*(1/2+8*c+2*c^2)-t*(1/2+η) ≤ -(t*η/4)
  have tp : 0 < t := tilt_pos hη
  have cp : 0 < c := scale_pos hη
  have h₁ : c ≤ 1 := min_le_left _ _
  have h₂ : c ≤ η/20 := min_le_right _ _
  have hc : 1/2+8*c+2*c^2 ≤ 1/2+η/2 := by
    nlinarith only [mul_nonneg cp.le (sub_nonneg.2 h₁),h₂]
  have idt : t*(1+η)=η/8 := by dsimp [t,tilt];field_simp
  have small : 2*t<1 := by
    change 2*(η/(8*(1+η)))<1
    rw [←mul_div_assoc,div_lt_one (by positivity)]
    linarith
  have hpos : 0 < 1-2*t := by linarith
  have ea := (le_div_iff₀ hpos).1
    (Real.exp_bound_div_one_sub_of_interval (show 0 ≤ 2*t by positivity) small)
  let a := (exp (2*t)-1)/2
  have ap : 0 ≤ a := by dsimp [a];have := Real.one_le_exp_iff.2 (show 0 ≤ 2*t by positivity);linarith
  have ha : a*(1-2*t) ≤ t := by dsimp [a];nlinarith only [ea]
  have ht : 1/2+η/2 ≤ (1/2+3*η/4)*(1-2*t) := by
    nlinarith only [idt,mul_nonneg tp.le (show 0≤1/2+η/4 by positivity)]
  have hab : a*(1/2+η/2) ≤ t*(1/2+3*η/4) := by
    apply (mul_le_mul_iff_of_pos_right hpos).mp
    calc
      _ = (a*(1-2*t))*(1/2+η/2) := by ring
      _ ≤ t*(1/2+η/2) := mul_le_mul_of_nonneg_right ha (by positivity)
      _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht tp.le
  have final := (mul_le_mul_of_nonneg_left hc ap).trans hab
  change a*_ - _ ≤ _
  linarith only [final]

theorem revealed_base : 4*exp (-2) < 1 := by
  have H := Real.add_one_lt_exp (show (1:ℝ)≠0 by norm_num)
  have hu : 2 < exp 1 := by linarith
  have ht : 4 < exp 2 := by
    rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
    nlinarith [mul_pos (sub_pos.2 hu) (show 0<exp 1+2 by positivity)]
  rw [Real.exp_neg,←div_eq_mul_inv,div_lt_one (Real.exp_pos _)]
  exact ht

#print axioms conditional_rate
end Green91QueryTailConstants
