import Green39PackedDeletionRate

/-! # The square-root coupon scale with a logarithmic correction -/

open Filter Real Green39CouponWindowScale Green39SquareSliceDepthLimit Green39SquareSpacingScales
open Green39UniformSpacingApproximation
open scoped Topology

namespace Green39LocalWidthNormalization

theorem ratio (k w : ℕ → ℕ) {c : ℝ} (grow : Tendsto k atTop atTop)
    (center : Tendsto (fun u => (w u:ℝ)/k u-log (k u)-log (log (k u))) atTop (𝓝 c)) :
    Tendsto (fun u => ((w u:ℝ)/k u)/log (k u)) atTop (𝓝 1) := by
  have logs := log_top.comp grow
  have sm := isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp logs
  have lim := ((center.div_atTop logs).add sm).add_const (1:ℝ)
  simp only [zero_add] at lim
  apply lim.congr'
  filter_upwards [logs.eventually_gt_atTop 0] with u hu
  change 0 < log (k u) at hu
  change ((w u:ℝ)/k u-log (k u)-log (log (k u)))/log (k u)+
    log (log (k u))/log (k u)+1 = _
  field_simp
  ring

theorem shape (k w : ℕ → ℕ) {c : ℝ} (grow : Tendsto k atTop atTop)
    (center : Tendsto (fun u => (w u:ℝ)/k u-log (k u)-log (log (k u))) atTop (𝓝 c)) :
    Tendsto (fun u => ((w u:ℝ)/k u)/k u) atTop (𝓝 0) ∧
    ∀ᶠ u in atTop, (w u:ℝ) ≤ 2*(k u:ℝ)*log (k u) := by
  have kt : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have logs := log_top.comp grow
  have r := ratio k w grow center
  constructor
  · have h := r.mul ((log_loss 1).comp grow)
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [logs.eventually_gt_atTop 0] with u hl
    change 0 < log (k u) at hl
    change (w u:ℝ)/k u/log (k u)*((log (k u))^1/k u)=_
    rw [pow_one]
    field_simp
  · filter_upwards [kt.eventually_gt_atTop 0,logs.eventually_gt_atTop 0,
      r.eventually_lt_const (show (1:ℝ)<2 by norm_num)] with u hk hl rb
    change 0 < log (k u) at hl
    have bd := (div_lt_iff₀ hl).mp rb
    have res := (div_lt_iff₀ hk).mp bd
    linarith only [res, mul_comm (2*log (k u)) (k u:ℝ), mul_assoc (2:ℝ) (k u:ℝ) (log (k u)),
      mul_left_comm (2:ℝ) (k u:ℝ) (log (k u))]

theorem finite_error (p k w : ℕ → ℕ) (grow : Tendsto k atTop atTop)
    (squares : ∀ᶠ u in atTop, (k u)^2 ≤ p u)
    (positive : ∀ᶠ u in atTop, 0 < w u)
    (size : ∀ᶠ u in atTop, (w u:ℝ) ≤ 2*k u*log (k u)) :
    (∀ᶠ u in atTop, w u < p u-k u) ∧
      Tendsto (fun u => penalty (p u-1) (k u-1) (w u)) atTop (𝓝 0) := by
  have small := ((log_loss 1).comp grow).const_mul 5
  rw [mul_zero] at small
  have both : ∀ᶠ u in atTop, w u < p u-k u ∧
      penalty (p u-1) (k u-1) (w u) ≤ 200*(log (k u))^2/k u := by
    filter_upwards [grow.eventually_ge_atTop 2,(log_top.comp grow).eventually_ge_atTop 1,squares,positive,
      size,small.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with u hk hl sq wp sz sh
    have kp : 0 < (k u:ℝ) := by exact_mod_cast (show 0 < k u by omega)
    have adj : 5*log (k u)/(k u:ℝ)<1/4 := by
      simpa only [Function.comp_apply,pow_one,mul_div_assoc] using sh
    change 1 ≤ log (k u) at hl
    have v := Green39SquareSpacingBudget.bound (j:=1) hk sq hl (t:=0) wp sz (by
      push_cast
      linarith only [(div_lt_iff₀ kp).mp adj])
    norm_num at v
    exact v
  refine ⟨both.mono fun _ h => h.1,?_⟩
  have h := ((log_loss 2).comp grow).const_mul 200
  rw [mul_zero] at h
  apply squeeze_zero' (Eventually.of_forall fun _ => by dsimp [penalty];positivity) _ h
  filter_upwards [both] with u hu
  simpa only [Function.comp_apply,mul_div_assoc] using hu.2

#print axioms ratio
#print axioms shape
#print axioms finite_error

end Green39LocalWidthNormalization
