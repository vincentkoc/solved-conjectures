import Erdos478RootSizePerturbations

open Filter
open scoped Topology

namespace Erdos478.FiberLogSurvival

noncomputable def fraction (N H : ℕ → ℕ) (n : ℕ) : ℝ := (H n : ℝ)/N n
noncomputable def highProbe (N H : ℕ → ℕ) (n : ℕ) : ℝ := (1+perturb (H n))*fraction N H n
noncomputable def lowProbe (N H : ℕ → ℕ) (n : ℕ) : ℝ := (1-perturb (H n))*fraction N H n

theorem probes_zero (N H : ℕ → ℕ) (grow : Tendsto H atTop atTop)
    (sparse : Tendsto (fraction N H) atTop (𝓝 0)) :
    Tendsto (highProbe N H) atTop (𝓝 0) ∧ Tendsto (lowProbe N H) atTop (𝓝 0) := by
  have e := perturb_small H grow
  constructor
  · change Tendsto (fun n => (1+perturb (H n))*fraction N H n) atTop (𝓝 0)
    simpa only [add_zero,mul_zero] using (tendsto_const_nhds (x := (1:ℝ))).add e |>.mul sparse
  · change Tendsto (fun n => (1-perturb (H n))*fraction N H n) atTop (𝓝 0)
    simpa only [sub_zero,mul_zero] using (tendsto_const_nhds (x := (1:ℝ))).sub e |>.mul sparse

theorem probe_scales (N H : ℕ → ℕ) (z : ℕ → ℝ) {t : ℝ} (grow : Tendsto H atTop atTop)
    (scale : Tendsto (fun n => z n * fraction N H n) atTop (𝓝 t)) :
    Tendsto (fun n => z n * highProbe N H n) atTop (𝓝 t) ∧
    Tendsto (fun n => z n * lowProbe N H n) atTop (𝓝 t) := by
  have e := perturb_small H grow
  constructor
  · simpa only [highProbe,mul_left_comm (z _),add_zero,one_mul] using (tendsto_const_nhds (x := (1:ℝ))).add e |>.mul scale
  · simpa only [lowProbe,mul_left_comm (z _),sub_zero,one_mul] using (tendsto_const_nhds (x := (1:ℝ))).sub e |>.mul scale

theorem probe_room (N H : ℕ → ℕ) (grow : Tendsto H atTop atTop)
    (sparse : Tendsto (fraction N H) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, 0 < H n ∧ 0 < perturb (H n) ∧ perturb (H n) ≤ 1 ∧
      (0 ≤ highProbe N H n ∧ highProbe N H n < 1) ∧ (0 ≤ lowProbe N H n ∧ lowProbe N H n < 1) := by
  have lim := probes_zero N H grow sparse
  filter_upwards [grow.eventually_gt_atTop 0, (perturb_small H grow).eventually_lt_const zero_lt_one,
    lim.1.eventually_lt_const zero_lt_one,lim.2.eventually_lt_const zero_lt_one] with n hn he upper lower
  have pos := perturb_pos hn
  have base : 0 ≤ fraction N H n := by unfold fraction;positivity
  exact ⟨hn,pos,he.le,⟨mul_nonneg (by linarith) base,upper⟩,mul_nonneg (sub_nonneg.mpr he.le) base,lower⟩

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.probe_scales
#print axioms Erdos478.FiberLogSurvival.probe_room
