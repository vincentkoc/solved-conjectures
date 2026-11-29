import Mathlib

/-! # The probability increment and the gap between the two possible extensions -/

namespace Green51FibreLaws

noncomputable def cost (k q : ℝ) := 4*(q-1)/(k*q^2)
noncomputable def allowance (k : ℝ) := 4/k^2
noncomputable def splitGap (k : ℝ) := (2*k^2-3*k-1)/k^4

theorem cost_bounds {k q : ℝ} (hk : 2 ≤ k) (hq : k ≤ q) :
    0 < cost k q ∧ cost k q ≤ allowance k - allowance (k*q) := by
  have kp : 0 < k := by linarith
  have qp : 0 < q := by linarith
  have km : 0 < q-1 := by linarith
  constructor
  · unfold cost; positivity
  · unfold cost allowance
    field_simp [kp.ne',qp.ne']
    nlinarith only [mul_nonneg (by linarith : 0 ≤ q+1-k) km.le]

theorem split_exact {k : ℝ} (hk : 2 ≤ k) :
    cost k k - cost k (2*k) - allowance (k*(2*k)) = splitGap k ∧ 0 < splitGap k := by
  have kp : 0 < k := by linarith
  constructor
  · unfold cost allowance splitGap
    field_simp [kp.ne'];ring
  · unfold splitGap
    apply div_pos _ (by positivity)
    nlinarith only [sq_nonneg (k-2),hk]

end Green51FibreLaws
#print axioms Green51FibreLaws.cost_bounds
#print axioms Green51FibreLaws.split_exact
