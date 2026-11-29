import Erdos478ForecastListCutoffs

/-! # Polynomial capacity of an oracle label and finitely many correction positions -/

namespace Erdos478.CollisionPatterns
open Filter Topology Real
noncomputable section

theorem correction_budget {α τ : ℝ} (M : ℕ) (gap : α+(M:ℝ)<τ) :
    ∀ᶠ J : ℕ in atTop, ∀ L : ℕ, (L:ℝ)≤(J:ℝ)^α →
      ((L*((J+1)^M):ℕ):ℝ)≤(J:ℝ)^τ := by
  have grow := (tendsto_rpow_atTop (sub_pos.mpr gap)).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually_ge_atTop ((2:ℝ)^M),eventually_ge_atTop 1] with J huge one
  intro L size
  have pos : 0<(J:ℝ) := by exact_mod_cast (show 0<J by omega)
  have upper : (J:ℝ)+1≤2*(J:ℝ) := by linarith only [(by exact_mod_cast one : (1:ℝ)≤J)]
  push_cast
  calc
    _ ≤ (J:ℝ)^α * (2*(J:ℝ))^M :=
      mul_le_mul size (pow_le_pow_left₀ (by positivity) upper _) (by positivity) (by positivity)
    _ = (2:ℝ)^M * (J:ℝ)^(α+(M:ℝ)) := by rw [mul_pow,rpow_add pos,rpow_natCast];ring
    _ ≤ (J:ℝ)^(τ-(α+(M:ℝ)))*(J:ℝ)^(α+(M:ℝ)) :=
      mul_le_mul_of_nonneg_right huge (by positivity)
    _ = _ := by rw [← rpow_add pos,sub_add_cancel]

#print axioms correction_budget
end
end Erdos478.CollisionPatterns
