import Green51BinaryCriticalSeries

/-! # uniform decay of the exceptional rows and a numerical limiting interval -/

open scoped Pointwise

open Filter Green51CubicMatrixProfile
open scoped Topology

namespace Green51CubicMatrixProfile

noncomputable def fieldError (d h j : ℕ) : ℝ :=
  2*((2:ℝ)^(d+j)-1)*(3/5:ℝ)^(d+j+(h+j))

theorem field_error_bound (d h j : ℕ) :
    fieldError d h j ≤ (2:ℝ)^(d+1)*(18/25:ℝ)^j := by
  have small : (3/5:ℝ)^(d+h) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have pos : 0 ≤ (3/5:ℝ)^(d+j+(h+j)) := by positivity
  unfold fieldError
  calc
    _ ≤ 2*(2:ℝ)^(d+j)*(3/5:ℝ)^(d+j+(h+j)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sub_le_self _ (by norm_num)) (by norm_num)) pos
    _ = 2^(d+1)*(18/25:ℝ)^j*(3/5:ℝ)^(d+h) := by
      rw [show d+j+(h+j)=d+h+(j+j) by omega,pow_add (3/5:ℝ) (d+h) (j+j),pow_add (3/5:ℝ) j j,
        pow_add (2:ℝ) d j,pow_succ]
      rw [show (18/25:ℝ)=2*(3/5)*(3/5) by norm_num,mul_pow,mul_pow]
      ring
    _ ≤ _ := mul_le_of_le_one_right (by positivity) small

theorem field_decay (d h : ℕ) : Tendsto (fieldError d h) atTop (𝓝 0) := by
  have hz := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (18/25:ℝ))
    (by norm_num : (18/25:ℝ)<1)).const_mul ((2:ℝ)^(d+1))
  have nonneg (j : ℕ) : 0 ≤ fieldError d h j := by
    have p : 1 ≤ (2:ℝ)^(d+j) := one_le_pow₀ (by norm_num)
    unfold fieldError
    exact mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr p)) (by positivity)
  exact squeeze_zero nonneg (field_error_bound d h) (by simpa only [mul_zero] using hz)

theorem specific_mass :
    220642/1000000 < criticalMass 1 0 ∧ criticalMass 1 0 < 220644/1000000 := by
  have h := abs_le.mp (expansion_error 1 0 5)
  norm_num [coefficient,Finset.sum_range_succ,Nat.choose] at h
  constructor <;> linarith only [h.1,h.2]

end Green51CubicMatrixProfile

#print axioms Green51CubicMatrixProfile.fieldError
#print axioms Green51CubicMatrixProfile.field_error_bound
#print axioms Green51CubicMatrixProfile.field_decay
#print axioms Green51CubicMatrixProfile.specific_mass
