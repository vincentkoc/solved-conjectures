import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecialFunctions.Choose
import Mathlib.Tactic

/-! Leading coefficients of the shifted binomial counts appearing in the labeling rates. -/
namespace Erdos722.HigherRegularPacking
open Filter Topology Asymptotics
noncomputable section

theorem shifted_point_scale (n : ℕ → ℕ) {a : ℝ} (grow : Tendsto n atTop atTop)
    (scale : Tendsto (fun v : ℕ => (n v:ℝ)/v) atTop (𝓝 a)) (c : ℕ) :
    Tendsto (fun v : ℕ => ((n v-c:ℕ):ℝ)/v) atTop (𝓝 a) := by
  have lim := scale.sub (tendsto_const_div_atTop_nhds_zero_nat (c:ℝ))
  rw [sub_zero] at lim
  apply lim.congr'
  filter_upwards [grow.eventually_ge_atTop c] with v h
  rw [Nat.cast_sub h,sub_div]

theorem normalized_choose (n : ℕ → ℕ) {a : ℝ} (grow : Tendsto n atTop atTop)
    (scale : Tendsto (fun v : ℕ => (n v:ℝ)/v) atTop (𝓝 a)) (k : ℕ) :
    Tendsto (fun v : ℕ => ((n v).choose k:ℝ)/(v:ℝ)^k) atTop (𝓝 (a^k/k.factorial)) := by
  have eq : (fun v : ℕ => ((n v).choose k:ℝ)/(v:ℝ)^k) ~[atTop]
      (fun v : ℕ => ((n v:ℝ)^k/k.factorial)/(v:ℝ)^k) :=
    ((isEquivalent_choose k).comp_tendsto grow).div IsEquivalent.refl
  apply eq.tendsto_nhds_iff.mpr
  apply ((scale.pow k).div_const (k.factorial:ℝ)).congr'
  apply Eventually.of_forall
  intro v
  simp only [div_pow]
  ring

theorem normalized_shifted_choose (c k : ℕ) :
    Tendsto (fun v : ℕ => ((v-c).choose k:ℝ)/(v:ℝ)^k) atTop (𝓝 (1/(k.factorial:ℝ))) := by
  have scale : Tendsto (fun v : ℕ => (v:ℝ)/v) atTop (𝓝 1) := by
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with v hv
    simp [ne_of_gt hv]
  simpa only [one_pow] using normalized_choose (fun v : ℕ => v-c) (tendsto_sub_atTop_nat c)
    (shifted_point_scale id tendsto_id scale c) k

#print axioms shifted_point_scale
#print axioms normalized_choose
#print axioms normalized_shifted_choose
end
end Erdos722.HigherRegularPacking
