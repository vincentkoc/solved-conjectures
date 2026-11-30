import Green51FlatThresholdSlope
import Green51RankCutoffCalibration

/-! # Separating the thresholds for successive codimensions -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Real Filter Green51GaussianPlaneWindow
open scoped Topology

theorem slope_lt_succ {r : ℕ} (hr : 0< r) : slope r< slope (r+1) := by
  have hpow : (2:ℝ)^r<2^(r+1) := by rw [pow_succ];linarith [pow_pos (by norm_num : (0:ℝ)<2) r]
  have ord : clear r< clear (r+1) := by
    unfold clear
    linarith [one_div_lt_one_div_of_lt (show (0:ℝ)<2^r by positivity) hpow]
  have rd : 0< r+1 := Nat.succ_pos _
  have d₁ := neg_pos.mpr (log_clear_neg hr)
  have d₂ := neg_pos.mpr (log_clear_neg rd)
  have inv : -log (clear (r+1))≤ -log (clear r) := neg_le_neg (Real.strictMonoOn_log (clear_pos hr) (clear_pos rd) ord).le
  unfold slope
  apply lt_of_le_of_lt (div_le_div_of_nonneg_left (mul_nonneg (Nat.cast_nonneg _) (log_pos (by norm_num : (1:ℝ)<2)).le) d₂ inv) _
  apply (div_lt_div_iff_of_pos_right d₂).mpr
  push_cast
  nlinarith [log_pos (by norm_num : (1:ℝ)<2)]

theorem standardized_direction {r : ℕ} (hr : 0< r) {L : ℕ → ℝ} {a : ℝ}
    (ratio : Tendsto (fun n => L n/dimension n) atTop (𝓝 a)) :
    let f := fun n => (L n-flatTarget r n)/sqrt (flatTarget r n)
    (a< slope r → Tendsto f atTop atBot) ∧ (slope r< a → Tendsto f atTop atTop) := by
  intro f
  let c := slope r
  have cp : 0< c := slope_pos hr
  have h := (ratio.sub_const c).div_const (sqrt c)
  have grow := tendsto_sqrt_atTop.comp dimension_grows
  have eq (n : ℕ) : ((L n/dimension n-c)/sqrt c)*sqrt (dimension n)=f n := by
    have dp : 0< dimension n := by unfold dimension;positivity
    have ds := (sqrt_pos.mpr dp).ne'
    have cs := (sqrt_pos.mpr cp).ne'
    dsimp [f,flatTarget]
    change ((L n/dimension n-c)/sqrt c)*sqrt (dimension n)=(L n-c*dimension n)/sqrt (c*dimension n)
    rw [sqrt_mul cp.le]
    field_simp
    rw [sq_sqrt dp.le]
    ring
  constructor
  · intro below
    have neg : (a-c)/sqrt c<0 := div_neg_of_neg_of_pos (sub_neg.mpr below) (sqrt_pos.mpr cp)
    exact (h.neg_mul_atTop neg grow).congr' (Eventually.of_forall eq)
  · intro above
    have pos : 0<(a-c)/sqrt c := div_pos (sub_pos.mpr above) (sqrt_pos.mpr cp)
    exact (h.pos_mul_atTop pos grow).congr' (Eventually.of_forall eq)

theorem critical_ratio {r : ℕ} (hr : 0< r) {L : ℕ → ℝ} {x : ℝ}
    (center : Tendsto (fun n => (L n-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x)) :
    Tendsto (fun n => L n/dimension n) atTop (𝓝 (slope r)) := by
  have h := ((center_grows (target_pos hr) (target_grows hr) center).1).mul_const (slope r)
  rw [one_mul] at h
  apply h.congr'
  apply Eventually.of_forall
  intro n
  have dp : 0< dimension n := by unfold dimension;positivity
  change L n/(slope r*dimension n)*slope r=L n/dimension n
  field_simp [(slope_pos hr).ne',dp.ne']

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.slope_lt_succ
#print axioms Green51FixedCodimensionFlats.standardized_direction
#print axioms Green51FixedCodimensionFlats.critical_ratio
