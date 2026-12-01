import Green51InversePowerDimensionGap

/-! # Asymptotic budgets for growing ranks of additive perturbations -/

open scoped Pointwise

open Filter
open scoped Topology

namespace Green51CompressedCubicRows

theorem rank_window (N : ℕ) (C : ℝ) {ε : ℝ} (pos : 0 < ε) (m R : ℕ → ℕ)
    (gap : Tendsto (fun n => m n-R n*N) atTop atTop) :
    ∀ᶠ n in atTop, ((2:ℝ)^(R n))^N*C ≤ ε^N*2^(m n) := by
  have large := (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : 1 < (2:ℝ))).comp gap
  have near := (tendsto_const_nhds (x := C)).div_atTop large
  filter_upwards [near.eventually_lt_const (pow_pos pos N),gap.eventually_ge_atTop 1] with n hn room
  change C/2^(m n-R n*N) < ε^N at hn
  change 1 ≤ m n-R n*N at room
  have cap := (div_le_iff₀ (by positivity)).mp hn.le
  calc _ ≤ ((2:ℝ)^(R n))^N*(ε^N*2^(m n-R n*N)) := mul_le_mul_of_nonneg_left cap (by positivity)
       _ = ε^N*2^(R n*N+(m n-R n*N)) := by rw [pow_add,←pow_mul]; ring
       _ = _ := by rw [Nat.add_sub_of_le (by omega : R n*N ≤ m n)]

end Green51CompressedCubicRows

#print axioms Green51CompressedCubicRows.rank_window
