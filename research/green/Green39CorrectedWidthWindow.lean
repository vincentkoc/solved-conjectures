import Green39SparseCatalogueLower
import Green39LocalizedCouponExponent

/-! # The finite-budget probability at the corrected interval width -/

open Filter Real Green39ContainedSampleRooting Green39DirectedGapMarks Green39PackedDeletionRate
open Green39LocalizedCouponExponent Green39IndependentSliceProbability
open scoped Topology

namespace Green39CorrectedWidthWindow

theorem room (p k m : ℕ → ℕ) (grow : Tendsto k atTop atTop)
    (sq : ∀ᶠ u in atTop, (k u)^2 ≤ p u)
    (small : Tendsto (fun u => ((m u:ℝ)/k u)/k u) atTop (𝓝 0)) :
    ∀ᶠ u in atTop, m u < p u ∧ 2*(m u+k u-1) ≤ p u-k u := by
  filter_upwards [grow.eventually_ge_atTop 8,sq,
    small.eventually_lt_const (show (0:ℝ)<1/4 by norm_num)] with u hk hsq h
  have kp : 0 < (k u:ℝ) := by exact_mod_cast (show 0 < k u by omega)
  have low := (div_lt_iff₀ kp).mp ((div_lt_iff₀ kp).mp h)
  have four : 4*m u < (k u)^2 := by
    exact_mod_cast (show 4*(m u:ℝ) < (k u:ℝ)^2 by nlinarith only [low])
  have th : 6*k u ≤ (k u)^2 := by nlinarith
  constructor <;> omega

theorem at_window (p k m : ℕ → ℕ) [∀ u, NeZero (p u)] {c : ℝ} (grow : Tendsto k atTop atTop)
    (sq : ∀ᶠ u in atTop, (k u)^2 ≤ p u ∧ p u < (k u+1)^2)
    (center : Tendsto (fun u => (m u:ℝ)/k u-log (k u)-log (log (k u))) atTop (𝓝 c))
    (B : ℕ) {ε : ℝ} (ep : 0 < ε) :
    ∀ᶠ u in atTop, chance (within (progression (1:ZMod (p u)) (m u)) (B*k u)) (k u)
      < exp ((B:ℝ)*log 2-intensity c/2)+ε := by
  let y := fun u => cost (k u) (p u-k u) (m u+k u-1) (k u)
  let l := fun u => log (k u)
  have logs := Green39CouponWindowScale.log_top.comp grow
  have shape' := Green39LocalWidthNormalization.shape k m grow center
  have fit := room p k m grow (sq.mono fun _ h => h.1) shape'.1
  have scaled := scale p k m grow sq center
  have pos := positive c
  have small : Tendsto y atTop (𝓝 0) := by
    apply (scaled.div_atTop logs).congr'
    filter_upwards [logs.eventually_gt_atTop 0] with u hl
    change 0 < l u at hl
    change (l u*y u)/l u = y u
    field_simp
  have bins : Tendsto (fun u => ((m u/k u:ℕ):ℝ)/l u) atTop (𝓝 1) := by
    have r := (Green39LocalWidthNormalization.ratio k m grow center).sub
      (Green39SparseCatalogueLower.quotient_error k m grow)
    rw [sub_zero] at r
    apply r.congr
    intro u
    dsimp [l]
    ring
  have prod := bins.mul scaled
  rw [one_mul] at prod
  have numerator : Tendsto (fun u => ((m u/k u:ℕ):ℝ)*y u) atTop (𝓝 (intensity c)) := by
    apply prod.congr'
    filter_upwards [logs.eventually_gt_atTop 0] with u hl
    change 0 < l u at hl
    change ((m u/k u:ℕ):ℝ)/l u*(l u*y u)=_
    field_simp
  have denom := (tendsto_const_nhds (x:=(2:ℝ))).mul (tendsto_const_nhds.add small (a:=(1:ℝ)))
  rw [add_zero,mul_one] at denom
  have rate := numerator.div denom (by norm_num)
  have expLimit := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds (x:=(B:ℝ)*log 2)).sub rate)
  filter_upwards [expLimit.eventually_lt_const (lt_add_of_pos_right _ ep),
    scaled.eventually_const_lt pos,logs.eventually_gt_atTop 0,fit,grow.eventually_ge_atTop 2,sq] with u bound yl hl ok hk sq'
  have yp : 0 ≤ y u := by
    change 0 < l u*y u at yl
    change 0 < l u at hl
    exact ((mul_pos_iff_of_pos_left hl).mp yl).le
  exact (Green39SparseCatalogueLower.finite hk (by nlinarith [sq'.1] : k u ≤ p u) ok.1 ok.2 B yp).trans_lt bound

#print axioms room
#print axioms at_window

end Green39CorrectedWidthWindow
