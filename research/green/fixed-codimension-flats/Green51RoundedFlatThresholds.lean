import Green51FlatThresholdSlope

/-! # Bounding expected graph counts at fixed displacements about the critical size -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Real

noncomputable def lowerIndex (n r t : ℕ) := ⌊slope r*n⌋₊-t
noncomputable def upperIndex (n r t : ℕ) := ⌊slope r*n⌋₊+t+1

theorem below_mean {n r t : ℕ} (hr : 0< r) (space : t≤⌊slope r*n⌋₊) :
    exp ((t:ℝ)*(-log (clear r)))≤ graphMean n r (lowerIndex n r t) := by
  have fl := Nat.floor_le (mul_nonneg (slope_pos hr).le (Nat.cast_nonneg n))
  rw [mean_exponential n _ hr]
  apply exp_le_exp.mpr
  unfold lowerIndex
  rw [Nat.cast_sub space,mul_neg,←neg_mul]
  exact mul_le_mul_of_nonpos_right (by linarith) (log_clear_neg hr).le

theorem above_mean (n t : ℕ) {r : ℕ} (hr : 0< r) :
    graphMean n r (upperIndex n r t)≤ exp ((t:ℝ)*log (clear r)) := by
  rw [mean_exponential n _ hr]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonpos_right _ (log_clear_neg hr).le
  have fl := Nat.lt_floor_add_one (slope r*n)
  unfold upperIndex
  push_cast
  linarith

theorem cut_distance {n r t : ℕ} (hr : 0< r) (space : t≤⌊slope r*n⌋₊) :
    |(lowerIndex n r t:ℝ)-slope r*(n+r)|≤ slope r*r+t+1 ∧
    |(upperIndex n r t:ℝ)-slope r*(n+r)|≤ slope r*r+t+1 := by
  have fl := Nat.lt_floor_add_one (slope r*n)
  have low := Nat.floor_le (mul_nonneg (slope_pos hr).le (Nat.cast_nonneg n))
  have cp : 0≤ slope r*(r:ℝ) := mul_nonneg (slope_pos hr).le (Nat.cast_nonneg r)
  unfold lowerIndex upperIndex
  rw [Nat.cast_sub space]
  push_cast
  constructor <;> apply abs_le.mpr <;> constructor <;> nlinarith

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.below_mean
#print axioms Green51FixedCodimensionFlats.above_mean
#print axioms Green51FixedCodimensionFlats.cut_distance
