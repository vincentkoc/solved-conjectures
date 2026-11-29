import ThetaHardyCriticalSpacing

/-! Away from a critical product the binomial response saturates or vanishes. -/
noncomputable section
open Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySpacingBands
open ThetaHardyResonantWeights ThetaHardyDegreeSpacing ThetaHardyCriticalSpacing
open ThetaHardyBinomialWeights ThetaHardyEndpointWeights ThetaHardyLatticeEnvelope

lemma normalized {d : ℕ → ℝ} {a : ℝ} (h : Tendsto (fun k => spacing k (d k)) atTop (𝓝 a))
    {M : ℕ} (hm : 0<M) :
    Tendsto (fun k => log (mass k (d k) M)/log ((k:ℝ)+1)) atTop (𝓝 (1-a*log M)) := by
  have g : Tendsto (fun k : ℕ => log ((k:ℝ)+1)) atTop atTop := tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=1)))
  have H := ((tendsto_log_nat_add_one_sub_log.div_atTop g).const_sub 1).sub (h.mul_const (log M))
  rw [sub_zero] at H
  apply H.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [log_mass hk hm,spacing]
  have l := log_pos (show (1:ℝ)<(k:ℝ)+1 by linarith only [(Nat.cast_pos.mpr hk : (0:ℝ)<k)])
  field_simp [l.ne']
  ring

lemma identifies {d : ℕ → ℝ} (hd : ∀ k,0<d k) {a : ℝ} (h : Tendsto (fun k => spacing k (d k)) atTop (𝓝 a))
    {M : ℕ} (hm : 0<M) :
    (a*log M<1 → Tendsto (fun k => weight k (d k) M) atTop (𝓝 1)) ∧
    (1<a*log M → Tendsto (fun k => weight k (d k) M) atTop (𝓝 0)) := by
  have g : Tendsto (fun k : ℕ => log ((k:ℝ)+1)) atTop atTop := tendsto_log_atTop.comp
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).atTop_add (tendsto_const_nhds (x:=1)))
  have eq : (fun k : ℕ => log (mass k (d k) M)/log ((k:ℝ)+1)*log ((k:ℝ)+1)) =ᶠ[atTop]
      (fun k => log (mass k (d k) M)) := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    exact div_mul_cancel₀ _ (log_pos (by linarith only [(Nat.cast_pos.mpr hk : (0:ℝ)<k)])).ne'
  have pos : ∀ᶠ k : ℕ in atTop,0< mass k (d k) M := by
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [mass,ThetaHardyLatticeEnvelope.multiplier_form hm]
    exact mul_pos (Nat.cast_pos.mpr hk) (rpow_pos_of_pos (Nat.cast_pos.mpr hm) _)
  constructor
  · intro low
    apply saturates hd hm
    apply (tendsto_exp_atTop.comp (((normalized h hm).pos_mul_atTop (sub_pos.mpr low) g).congr' eq)).congr'
    exact pos.mono (fun k t => exp_log t)
  · intro high
    have neg := tendsto_neg_atTop_atBot.comp ((normalized h hm).neg.pos_mul_atTop (neg_pos.mpr (sub_neg.mpr high)) g)
    have E : Tendsto (fun k => log (mass k (d k) M)) atTop atBot := by
      apply neg.congr'
      filter_upwards [eq] with k t
      simpa only [Function.comp_apply,Pi.neg_apply,neg_mul,neg_neg] using t
    have zero : Tendsto (fun k => mass k (d k) M) atTop (𝓝 0) :=
      (tendsto_exp_atBot.comp E).congr' (pos.mono (fun k t => exp_log t))
    simpa only [neg_zero,exp_zero,sub_self] using boundary zero

#print axioms normalized
#print axioms identifies
end Arxiv.«2501.03234».ThetaHardySpacingBands
