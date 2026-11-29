import Erdos478StretchedForecastScale

/-! # Error terms on stretched-exponential forecast lists -/

namespace Erdos478.CollisionPatterns
open Filter Topology Real BinaryGap BandWeights
open scoped Classical
noncomputable section

theorem stretch_band_mass (input : countingInput broad (1/3)) {η : ℝ} (hp : 0<η) :
    Tendsto (fun J => (harmonicMass broad J-harmonicMass broad (stretchCut η J))/log (log J))
      atTop (𝓝 ((1-η)/3)) := by
  have m := reciprocal_limit (by norm_num : (0:ℝ)<1/3) input
  have L := m.sub ((m.comp (stretch_cut_growth hp)).mul (loglog_stretch_cut hp))
  rw [show (1/3:ℝ)-(1/3)*η=(1-η)/3 by ring] at L
  apply L.congr'
  filter_upwards [(loglog_grows.comp (stretch_cut_growth hp)).eventually_gt_atTop 0,
    loglog_grows.eventually_gt_atTop 0] with J s j
  change harmonicMass broad J/log (log J)-harmonicMass broad (stretchCut η J)/log (log (stretchCut η J))*
    (log (log (stretchCut η J))/log (log J))=_
  change 0<log (log (stretchCut η J)) at s
  field_simp [s.ne',j.ne']

theorem stretch_fee {η B : ℝ} (hp : 0<η) :
    ∀ᶠ J : ℕ in atTop, ∀ L : ℕ, (L:ℝ)≤exp (stretchScale η J) →
      ((L-1:ℕ):ℝ)/(stretchCut η J:ℝ)≤exp (-B*log (log J)) := by
  have l := (isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ)))
  have small := l.const_mul B
  rw [mul_zero] at small
  filter_upwards [small.eventually_lt_const zero_lt_one,(stretch_scale_growth hp).eventually_gt_atTop 0]
    with J hJ pos
  intro L bound
  let C : ℝ := stretchCap η J
  have ce : exp (stretchScale η J)≤C := Nat.le_ceil _
  have cp := (exp_pos _).trans_le ce
  have cap : ((L-1:ℕ):ℝ)≤C := (by exact_mod_cast Nat.sub_le L 1 : ((L-1:ℕ):ℝ)≤L).trans (bound.trans ce)
  change B*(log (log J)/stretchScale η J)<1 at hJ
  rw [← mul_div_assoc,div_lt_one pos] at hJ
  change ((L-1:ℕ):ℝ)/(((stretchCap η J)^2:ℕ):ℝ)≤_
  rw [Nat.cast_pow]
  calc
    _ ≤ C/C^2 := div_le_div_of_nonneg_right cap (sq_nonneg C)
    _ = C⁻¹ := by field_simp [cp.ne']
    _ ≤ (exp (stretchScale η J))⁻¹ := inv_anti₀ (exp_pos _) ce
    _ = exp (-stretchScale η J) := (exp_neg _).symm
    _ ≤ _ := exp_le_exp.mpr (by linarith)

theorem stretch_euler_rate (input : countingInput broad (1/3)) {η B : ℝ} (hp : 0<η)
    (h1 : η<1) (hB : B<(1-η)/3) : ∀ᶠ J : ℕ in atTop,
    forecastProduct (stretchCut η J) J≤exp (-B*log (log J)) := by
  filter_upwards [(stretch_band_mass input hp).eventually_const_lt hB,loglog_grows.eventually_gt_atTop 0,
    (stretch_cut_growth hp).eventually_gt_atTop 0,stretch_cut_order hp h1] with J h pos cut order
  have gain := (lt_div_iff₀ pos).mp h
  have bd := (band_log_product cut order).2
  have p : 0<forecastProduct (stretchCut η J) J := by
    apply Finset.prod_pos
    intro l hl
    exact sub_pos.mpr (inv_lt_one_of_one_lt₀ (by exact_mod_cast (forecastBand_mem.mp hl).1.one_lt))
  rw [← exp_log p]
  exact exp_le_exp.mpr (by linarith only [gain,bd])

#print axioms stretch_band_mass
#print axioms stretch_fee
#print axioms stretch_euler_rate
end
end Erdos478.CollisionPatterns
