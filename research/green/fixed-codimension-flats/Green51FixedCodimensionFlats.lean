import Green51CalibratedFlatReadout
import Green51FlatReferenceEnvelopes
import Green51ExactFlatProbabilities
import Green51SuccessiveFlatSlopes

/-! # The limiting largest affine dimension of a Bernoulli binary sumset -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Filter Real Green51GrowingOmissionLaw Green51GaussianPlaneWindow
open scoped Topology

theorem outside {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1) :
    let f := fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)
    (Tendsto f atTop atBot → Tendsto (fun n => readout n r (p n)) atTop (𝓝 1)) ∧
    (Tendsto f atTop atTop → Tendsto (fun n => readout n r (p n)) atTop (𝓝 0)) :=
  outside_reference hr p valid (Green51FixedCodimensionFlats.calibrated hr)

theorem jump_limit {r : ℕ} {p : ℕ → ℝ} {a b : ℝ}
    (high : Tendsto (fun n => readout n (r+1) (p n)) atTop (𝓝 a))
    (low : Tendsto (fun n => readout n r (p n)) atTop (𝓝 b)) :
    Tendsto (fun n => exactDimension n (r+1) (p n)) atTop (𝓝 (a-b)) := by
  apply (high.sub low).congr'
  filter_upwards [eventually_ge_atTop r] with n h
  exact (dimension_jump n r (p n) (by omega)).symm

theorem between {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    {a : ℝ} (l : slope r< a) (u : a< slope (r+1))
    (rate : Tendsto (fun n => hole_mean n (p n)/dimension n) atTop (𝓝 a)) :
    Tendsto (fun n => exactDimension n (r+1) (p n)) atTop (𝓝 1) := by
  have R := Nat.succ_pos r
  have high := (outside R p valid).1 ((standardized_direction R rate).1 u)
  have low := (outside hr p valid).2 ((standardized_direction hr rate).2 l)
  simpa only [sub_zero] using jump_limit high low

theorem critical_dimensions {r : ℕ} (hr : 0< r) (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    {x : ℝ} (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget (r+1) n)/sqrt (flatTarget (r+1) n)) atTop (𝓝 x)) :
    Tendsto (fun n => exactDimension n (r+1) (p n)) atTop (𝓝 (normalCDF (-x))) ∧
    Tendsto (fun n => exactDimension n (r+2) (p n)) atTop (𝓝 (1-normalCDF (-x))) := by
  have R := Nat.succ_pos r
  have rate := critical_ratio R center
  have low := (outside hr p valid).2 ((standardized_direction hr rate).2 (slope_lt_succ hr))
  have mid := Green51FixedCodimensionFlats.original R p valid center
  have next := (outside (Nat.succ_pos (r+1)) p valid).1 ((standardized_direction (Nat.succ_pos (r+1)) rate).1 (slope_lt_succ R))
  exact ⟨by simpa only [sub_zero] using jump_limit mid low,jump_limit next mid⟩

theorem twice_dimension (p : ℕ → ℝ) (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (rate : Tendsto (fun n => hole_mean n (p n)/dimension n) atTop (𝓝 2)) :
    Tendsto (fun n => exactDimension n 2 (p n)) atTop (𝓝 1) := by
  apply between (r:=1) (by decide) p valid (a:=2) _ _ rate
  · rw [slope_one];norm_num
  · change 2< slope 2
    rw [rank_two_slope]
    apply (lt_div_iff₀ (log_pos (by norm_num : (1:ℝ)<4/3))).mpr
    linarith [Real.strictMonoOn_log (by norm_num : (0:ℝ)<4/3) (by norm_num : (0:ℝ)<2) (by norm_num : (4/3:ℝ)<2)]

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.outside
#print axioms Green51FixedCodimensionFlats.jump_limit
#print axioms Green51FixedCodimensionFlats.between
#print axioms Green51FixedCodimensionFlats.critical_dimensions
#print axioms Green51FixedCodimensionFlats.twice_dimension
