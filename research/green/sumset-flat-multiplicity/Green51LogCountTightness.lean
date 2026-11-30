import Green51SumsetMultiplicityBound
import Green51FlatWindowCalibration

/-! # Tight logarithmic errors at arbitrary diverging cutoffs -/

open scoped Pointwise

namespace Green51FlatMultiplicityLaw
open Filter Real Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51FixedCodimensionFlats Green51GaussianPlaneWindow
open scoped Topology

theorem cap_decay {r : ℕ} (hr : 0< r) : Tendsto (errorCap r) atTop (𝓝 0) := by
  have l : Tendsto (fun t : ℝ => 2*(2:ℝ)^(r*(r+1))/exp t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_exp_atTop
  have h : Tendsto (fun t : ℝ => ((r:ℝ)*2^(r*r))/(exp t)^(1/(r:ℝ))) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop (show (0:ℝ)<1/r by positivity)).comp tendsto_exp_atTop)
  unfold errorCap
  simpa only [mul_zero,add_zero] using l.add (h.const_mul 4)

theorem vanishing_error {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) (t : ℕ → ℝ)
    (grow : Tendsto t atTop atTop) (live : ∀ᶠ n : ℕ in atTop,1≤ hole_mean n (p n))
    (tiny : Tendsto (fun n => budget n (p n)) atTop (𝓝 0))
    (err : Tendsto (fun n => transferError n (p n)) atTop (𝓝 0)) :
    Tendsto (fun n => failure n r (p n) (t n)) atTop (𝓝 0) := by
  have z := ((cap_decay hr).comp grow).add err
  rw [add_zero] at z
  apply squeeze_zero' (Eventually.of_forall fun n => (prob_unit (p n).2.1 (p n).2.2 _ _).1) _ z
  filter_upwards [eventually_ge_atTop r,grow.eventually_ge_atTop (log 2),live,
    tiny.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/1024))] with n room cut l b
  exact physical_bound hr (by omega) (p n) cut l b.le

theorem critical_error {r : ℕ} (hr : 0< r) (p : ℕ → Set.Icc (0:ℝ) 1) {x : ℝ}
    (center : Tendsto (fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)) atTop (𝓝 x))
    (t : ℕ → ℝ) (grow : Tendsto t atTop atTop) :
    Tendsto (fun n => failure n r (p n) (t n)) atTop (𝓝 0) := by
  have cap := linear_cap hr center
  have hc : 0≤2*slope r := mul_nonneg (by norm_num) (slope_pos hr).le
  have live := ((center_grows (target_pos hr) (target_grows hr) center).2).eventually_ge_atTop 1
  exact vanishing_error hr p t grow live (linear_mark_budget p hc cap).2.2.2 (transfer_decay p hc cap)

end Green51FlatMultiplicityLaw

#print axioms Green51FlatMultiplicityLaw.cap_decay
#print axioms Green51FlatMultiplicityLaw.vanishing_error
#print axioms Green51FlatMultiplicityLaw.critical_error
