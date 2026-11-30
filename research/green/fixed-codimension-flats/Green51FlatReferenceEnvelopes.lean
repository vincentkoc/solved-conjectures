import Green51FlatSamplingOrder
import Green51RankCutoffCalibration

/-! # Reference sampling rates control both sides of every fixed-codimension window -/

open scoped Pointwise

namespace Green51FixedCodimensionFlats
open Filter Real Green51GrowingOmissionLaw Green51OmissionHyperplaneWindow Green51GaussianPlaneWindow
open scoped Topology

theorem outside_reference {r : ℕ} (hr : 0< r) (p : ℕ → ℝ)
    (valid : ∀ᶠ n : ℕ in atTop,p n∈Set.Icc (0:ℝ) 1)
    (reference : ∀ z : ℝ,∃ q : ℕ → ℝ,(∀ n,q n∈Set.Icc (0:ℝ) 1) ∧
      (∀ᶠ n : ℕ in atTop,hole_mean n (q n)=flatTarget r n+z*sqrt (flatTarget r n)) ∧
      Tendsto (fun n => readout n r (q n)) atTop (𝓝 (normalCDF (-z)))) :
    let f := fun n => (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)
    (Tendsto f atTop atBot → Tendsto (fun n => readout n r (p n)) atTop (𝓝 1)) ∧
    (Tendsto f atTop atTop → Tendsto (fun n => readout n r (p n)) atTop (𝓝 0)) := by
  intro f
  constructor
  · intro small
    rw [Metric.tendsto_nhds]
    intro ε ep
    obtain ⟨y,hy⟩ := (normal_tails.2.eventually (lt_mem_nhds (show 1-ε/2<(1:ℝ) by linarith))).exists
    obtain ⟨q,qv,mean,law⟩ := reference (-y)
    rw [neg_neg] at law
    have lower := law.eventually (lt_mem_nhds (show 1-ε< normalCDF y by linarith))
    filter_upwards [valid,mean,small.eventually_le_atBot (-y),lower] with n pv h near l
    change (hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n)≤ -y at near
    have bound := (div_le_iff₀ (sqrt_pos.mpr (target_pos hr n))).mp near
    have cmp := readout_by_mean n r (qv n) pv (by rw [h];linarith only [bound])
    have cap : readout n r (p n)≤1 := (prob_unit pv.1 pv.2 _ _).2
    rw [Real.dist_eq,abs_lt]
    constructor <;> linarith
  · intro large
    rw [Metric.tendsto_nhds]
    intro ε ep
    obtain ⟨y,hy⟩ := (normal_tails.1.eventually (gt_mem_nhds (show (0:ℝ)<ε/2 by linarith))).exists
    obtain ⟨q,qv,mean,law⟩ := reference (-y)
    rw [neg_neg] at law
    have upper := law.eventually (gt_mem_nhds (show normalCDF y<ε by linarith))
    filter_upwards [valid,mean,large.eventually_ge_atTop (-y),upper] with n pv h far u
    change -y≤(hole_mean n (p n)-flatTarget r n)/sqrt (flatTarget r n) at far
    have bound := (le_div_iff₀ (sqrt_pos.mpr (target_pos hr n))).mp far
    have cmp := readout_by_mean n r pv (qv n) (by rw [h];linarith only [bound])
    have nn : 0≤ readout n r (p n) := (prob_unit pv.1 pv.2 _ _).1
    rw [Real.dist_eq,sub_zero,abs_of_nonneg nn]
    linarith

end Green51FixedCodimensionFlats

#print axioms Green51FixedCodimensionFlats.outside_reference
