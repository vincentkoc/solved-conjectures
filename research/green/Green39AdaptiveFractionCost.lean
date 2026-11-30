import Green39CorrectedWidthWindow
import Green39LocalizedCoverTransport

/-! # Linear-density obstructions within a critical covering interval -/

open Filter Real Green39ContainedSampleRooting Green39DirectedGapMarks Green39PackedDeletionRate
open Green39LocalizedCouponExponent Green39IndependentSliceProbability Green39LocalizedCoverTransport
open scoped Topology

namespace Green39AdaptiveFractionCost

theorem critical (p k m : ℕ → ℕ) {c : ℝ} (grow : Tendsto k atTop atTop)
    (sq : ∀ᶠ u in atTop, (k u)^2 ≤ p u ∧ p u < (k u+1)^2)
    (center : Tendsto (fun u => (m u:ℝ)/k u-log (k u)) atTop (𝓝 c)) :
    Tendsto (fun u => cost (k u) (p u-k u) (m u+k u-1) (k u)) atTop (𝓝 (intensity c)) := by
  have kt : Tendsto (fun u => (k u:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp grow
  have unit := (tendsto_const_nhds (x:=(1:ℝ))).div_atTop kt
  have shifted : Tendsto (fun u => ((m u+k u-1:ℕ):ℝ)/k u-log (k u)) atTop (𝓝 (c+1)) := by
    have lim := (center.add_const 1).sub unit
    rw [sub_zero] at lim
    apply lim.congr'
    filter_upwards [grow.eventually_ge_atTop 2] with u hk
    have nz : (k u:ℝ) ≠ 0 := by exact_mod_cast (show k u ≠ 0 by omega)
    push_cast [Nat.cast_sub (show 1 ≤ m u+k u by omega)]
    field_simp
    ring
  have one : Tendsto (fun u => (k u:ℝ)/k u) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [kt.eventually_gt_atTop 0] with u hp
    rw [div_self hp.ne']
  have lim := cost_limit p k (fun u => m u+k u-1) k grow sq
    ((grow.eventually_ge_atTop 3).mono fun u h => by omega) shifted one
  simpa only [intensity,show c+1+1=c+2 by ring] using lim

theorem budget (p k m B : ℕ → ℕ) [∀ u, NeZero (p u)] {c b : ℝ} (grow : Tendsto k atTop atTop)
    (sq : ∀ᶠ u in atTop, (k u)^2 ≤ p u ∧ p u < (k u+1)^2)
    (center : Tendsto (fun u => (m u:ℝ)/k u-log (k u)) atTop (𝓝 c))
    (fraction : Tendsto (fun u => (B u:ℝ)/log (k u)) atTop (𝓝 b))
    (cut : b*log 2 < intensity c/(2*(1+intensity c))) :
    Tendsto (fun u => chance (movable (p:=p u) (m u) (B u*k u)) (k u)) atTop (𝓝 0) := by
  let y := fun u => cost (k u) (p u-k u) (m u+k u-1) (k u)
  let l := fun u => log (k u)
  have logs := Green39CouponWindowScale.log_top.comp grow
  have rate := critical p k m grow sq center
  have yp := positive c
  have fit := Green39CorrectedWidthWindow.room p k m grow (sq.mono fun _ h => h.1)
    (Green39SquareSpacingScales.lengths k m grow center).1
  have bins : Tendsto (fun u => ((m u/k u:ℕ):ℝ)/l u) atTop (𝓝 1) := by
    have r := ((center.div_atTop logs).add_const (1:ℝ)).sub
      (Green39SparseCatalogueLower.quotient_error k m grow)
    rw [zero_add,sub_zero] at r
    apply r.congr'
    filter_upwards [logs.eventually_gt_atTop 0] with u hl
    change 0 < l u at hl
    change ((m u:ℝ)/k u-l u)/l u+1-(((m u:ℝ)/k u-((m u/k u:ℕ):ℝ))/l u)=_
    field_simp
    ring
  have den := (tendsto_const_nhds (x:=(2:ℝ))).mul (tendsto_const_nhds.add rate (a:=(1:ℝ)))
  have e := (fraction.mul_const (log 2)).sub ((bins.mul rate).div den (by positivity))
  rw [one_mul] at e
  let Z := fun u => (B u:ℝ)*log 2-((m u/k u:ℕ):ℝ)*y u/(2*(1+y u))
  have norm : Tendsto (fun u => Z u/l u) atTop (𝓝 (b*log 2-intensity c/(2*(1+intensity c)))) := by
    apply e.congr
    intro u
    dsimp [Z,l,y]
    ring
  have neg := sub_neg.mpr cut
  have top := norm.neg.pos_mul_atTop (neg_pos.mpr neg) logs
  have low : Tendsto Z atTop atBot := by
    apply (tendsto_neg_atTop_atBot.comp top).congr'
    filter_upwards [logs.eventually_gt_atTop 0] with u hl
    change 0 < l u at hl
    change -(-(Z u/l u)*l u)=Z u
    field_simp
  apply squeeze_zero' (Eventually.of_forall fun u => by unfold chance;positivity) _ (tendsto_exp_atBot.comp low)
  filter_upwards [rate.eventually_const_lt yp,fit,grow.eventually_ge_atTop 2,sq] with u h ok hk sq'
  rw [probability]
  exact Green39SparseCatalogueLower.finite hk (by nlinarith [sq'.1] : k u ≤ p u) ok.1 ok.2 _ h.le

#print axioms critical
#print axioms budget

end Green39AdaptiveFractionCost
