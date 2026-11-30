import Green51SmallPowerRemainders

/-! # Limits of scaled powers when the accumulated perturbation vanishes -/

open scoped Pointwise

open Filter
open scoped Topology
namespace Green51GraphDoubleCovariance

theorem scaled_power_increment (n : ℕ→ℕ) (x k : ℕ→ℝ) {c : ℝ}
    (small : Tendsto (fun i => (n i:ℝ)*|x i|) atTop (𝓝 0))
    (first : Tendsto (fun i => k i*(n i:ℝ)*x i) atTop (𝓝 c)) :
    Tendsto (fun i => k i*((1+x i)^(n i)-1)) atTop (𝓝 c) := by
  let err := fun i => k i*((1+x i)^(n i)-1)-k i*(n i:ℝ)*x i
  have upper := first.abs.mul small
  have zero : Tendsto err atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (show Tendsto (fun i => |k i*(n i:ℝ)*x i| *((n i:ℝ)*|x i|)) atTop (𝓝 0) by simpa using upper)
    · exact Eventually.of_forall fun _ => norm_nonneg _
    · filter_upwards [small.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with i hi
      have h := (power_deviations (x i) (n i) hi).2
      rw [Real.norm_eq_abs,show err i=k i*((1+x i)^(n i)-1-(n i:ℝ)*x i) by dsimp [err];ring,abs_mul]
      apply (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans_eq
      simp only [abs_mul,abs_of_nonneg (Nat.cast_nonneg (α:=ℝ) (n i))]
      ring
  apply (show Tendsto (fun i => err i+k i*(n i:ℝ)*x i) atTop (𝓝 c) by simpa using zero.add first).congr'
  exact Eventually.of_forall fun i => by dsimp [err];ring

end Green51GraphDoubleCovariance

#print axioms Green51GraphDoubleCovariance.scaled_power_increment
