import Erdos478UniformBirthdayEnvelopes
import Mathlib.Analysis.Complex.ExponentialBounds

namespace Erdos478.FiberLogSurvival

theorem lowerCurve_one : (1/2 : ℝ) < lowerCurve 1 := by
  have e : Real.exp 1 < 4 := Real.exp_one_lt_d9.trans (by norm_num)
  have c := Real.exp_add (1/2:ℝ) (1/2)
  norm_num at c
  have z := Real.exp_pos (1/2:ℝ)
  have less : Real.exp (1/2:ℝ) < 2 := by nlinarith
  have id : -(1:ℝ)^2/2 = -(1/2) := by ring
  rw [lowerCurve,id,Real.exp_neg,←one_div]
  exact one_div_lt_one_div_of_lt z less

theorem upperCurve_two : upperCurve 2 < (1/2 : ℝ) := by
  have e : (5/2 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9.trans' (by norm_num)
  have sq := Real.exp_add 1 1
  norm_num at sq
  have pos := Real.exp_pos (2:ℝ)
  rw [upperCurve,Real.exp_neg,←div_eq_mul_inv]
  apply (div_lt_iff₀ pos).2
  nlinarith [mul_self_lt_mul_self (show (0:ℝ) ≤ 5/2 by norm_num) e]

theorem median_from_curves : ∃ ε : ℝ, 0 < ε ∧ ∀ p : ℕ, (∀ t ≥ 0, fitsCurves p ε t) →
    (1/2 : ℝ) < tail p 1 ∧ tail p 2 < (1/2 : ℝ) := by
  let a := lowerCurve 1 - 1/2
  let b := 1/2 - upperCurve 2
  have pa : 0 < a := sub_pos.mpr lowerCurve_one
  have pb : 0 < b := sub_pos.mpr upperCurve_two
  have hmin := lt_min pa pb
  refine ⟨min a b / 2,by positivity,?_⟩
  intro p band
  have h₁ := (band 1 (by norm_num)).1
  have h₂ := (band 2 (by norm_num)).2
  have lea := min_le_left a b
  have leb := min_le_right a b
  dsimp [a,b] at *
  constructor <;> linarith

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.median_from_curves
