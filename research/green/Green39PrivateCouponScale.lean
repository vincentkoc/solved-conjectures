import Green39LocalWidthNormalization

/-! # Normalized private-bin intensity at the second coupon scale -/

open Filter Real Green39LocalWidthNormalization Green39PackedDeletionRate Green39HoleGapMarginal
open Green39SquareSpacingScales Green39SquareSliceDepthLimit Green39CompositionPolyaStep
open scoped Topology

namespace Green39PrivateCouponScale

theorem normalized (p k w : ℕ → ℕ) {c : ℝ} (grow : Tendsto k atTop atTop)
    (sq : ∀ᶠ u in atTop, (k u)^2 ≤ p u ∧ p u < (k u+1)^2)
    (positive : ∀ᶠ u in atTop, 0 < w u)
    (center : Tendsto (fun u => (w u:ℝ)/k u-log (k u)-log (log (k u))) atTop (𝓝 c)) :
    Tendsto (fun u => ((k u:ℝ)*log (k u))*F (k u) (p u-k u) (w u)) atTop (𝓝 (exp (-c))) := by
  let L := fun u => (k u:ℝ)*log (k u)
  let v := fun u => exponent (p u) (k u) (w u)
  let W := fun u => L u*exp (-(v u))
  have logs := Green39CouponWindowScale.log_top.comp grow
  have shape' := shape k w grow center
  have err := exponent_error p k w w grow sq (Eventually.of_forall fun _ => le_rfl) shape'.1
  have lim := Real.continuous_exp.continuousAt.tendsto.comp (err.add center).neg
  rw [zero_add] at lim
  have approx : Tendsto W atTop (𝓝 (exp (-c))) := by
    apply lim.congr'
    filter_upwards [grow.eventually_ge_atTop 1,logs.eventually_gt_atTop 0] with u hk hl
    change 0 < log (k u) at hl
    have hp : 0 < (k u:ℝ) := by exact_mod_cast (show 0 < k u by omega)
    change exp (-(_ - _+(_-_-_))) = (k u:ℝ)*log (k u)*exp (-(exponent _ _ _))
    rw [show -(exponent (p u) (k u) (w u)-(w u:ℝ)/k u+
      ((w u:ℝ)/k u-log (k u)-log (log (k u)))) =
      log (k u)+log (log (k u))-exponent (p u) (k u) (w u) by ring,
      sub_eq_add_neg,exp_add,exp_add,exp_log hp,exp_log hl]
  have costs := finite_error p k w grow (sq.mono fun _ h => h.1) positive shape'.2
  have small := approx.mul costs.2
  rw [mul_zero] at small
  have delta : Tendsto (fun u => L u*F (k u) (p u-k u) (w u)-W u) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ small
    filter_upwards [grow.eventually_ge_atTop 1,logs.eventually_gt_atTop 0,sq,costs.1] with u hk hl hsq room
    change 0 < log (k u) at hl
    have nn : 0 ≤ L u := mul_nonneg (Nat.cast_nonneg _) hl.le
    have fit : k u ≤ p u := by nlinarith [hsq.1]
    have raw := Green39UniformSpacingApproximation.for_tail hk (a:=w u) (v:=w u) (b:=w u)
      le_rfl le_rfl room
    rw [Nat.add_sub_of_le fit] at raw
    change |(tail _ _ _:ℝ)/_-exp (-(v u))| ≤ exp (-(v u))*_ at raw
    change ‖L u*F _ _ _-(L u*exp (-(v u)))‖ ≤ (L u*exp (-(v u)))*_
    have sz (i n : ℕ) : (layer (Fin i) n).card = tail i n 0 := Green39PuncturePointProbabilities.size i n
    rw [Real.norm_eq_abs,←mul_sub,abs_mul,abs_of_nonneg nn,F,
      sz]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_left raw nn
  simpa only [zero_add,sub_add_cancel] using delta.add approx

#print axioms normalized

end Green39PrivateCouponScale
