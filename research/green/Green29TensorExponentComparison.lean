import Mathlib

/-! Polynomial factors and a fixed prefactor disappear in exponential comparisons. -/

namespace Green29TensorExponentComparison

open Filter Topology

theorem cancel {C M a b : ℝ} (hC : 0 < C) (ha : 0 < a) (hb : 0 ≤ b) (t : ℕ)
    (h : ∀ d : ℕ, 1 ≤ d → C*a^d ≤ M*(d:ℝ)^t*b^d) : a ≤ b := by
  by_contra! bad
  have rpos : 0 ≤ b/a := div_nonneg hb ha.le
  have rlt : b/a < 1 := (div_lt_one ha).mpr bad
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one t rpos rlt).const_mul M
  rw [mul_zero] at lim
  have below := lim.eventually (gt_mem_nhds hC)
  obtain ⟨d,hd,small⟩ := (Filter.eventually_ge_atTop 1 |>.and below).exists
  have cover := h d hd
  have lower : C ≤ M*((d:ℝ)^t * (b/a)^d) := by
    rw [div_pow,←mul_div_assoc,←mul_div_assoc,←mul_assoc]
    exact (le_div_iff₀ (pow_pos ha d)).mpr cover
  exact (not_lt_of_ge lower) small

end Green29TensorExponentComparison

#print axioms Green29TensorExponentComparison.cancel
