import Green39ProgressionSlopeLimit
import Green39EighthRootSlope

/-! # Positive fractions at a shrinking threshold and an adaptive direction -/

open Filter Topology Real Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39PrimeDirectionTails Green39ProgressionBudgetRegimes Green39EighthRootSlope
open Green39ProgressionSlopeLimit Green39CouponWindowScale

namespace Green39AdaptiveSlopeWindow

noncomputable def halfCentre (γ c : ℝ) (p : Prime) : ℝ := centre γ c (-1) p/2

theorem success {γ c a : ℝ} (range : γ≤1) (slope : Tendsto (fun p : Prime =>
    r γ c (-1) p/log (K p)) atTop (𝓝 a)) (headroom : 8*a<1) :
    Tendsto (selected γ c (halfCentre γ c)) atTop (𝓝 1) := by
  have comp := slope.mul log_ratio
  have rat : Tendsto (fun p : Prime => r γ c (-1) p/log (J p)) atTop (𝓝 (8*a)) := by
    rw [mul_comm 8 a]
    apply comp.congr'
    filter_upwards [sample_top.eventually (log_top.eventually_gt_atTop (0:ℝ))] with p pos
    field_simp
  have small := decay rat headroom
  have inv := tendsto_const_nhds.div_atTop (a:=(1:ℝ))
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp cutoff_top)
  have lim := (small.const_mul 664).add ((inv.pow 6).const_mul 16)
  simp only [zero_pow (by decide : 6≠0),mul_zero,add_zero] at lim
  have sep (p : Prime) : halfCentre γ c p<centre γ c (-1) p := by
    unfold halfCentre centre;linarith only [exp_pos (-r γ c (-1) p)]
  have tail := lower_tail range c _ (Eventually.of_forall sep)
  apply complement_limit
  apply squeeze_zero' (Eventually.of_forall (fun p => sub_nonneg.mpr (unit γ c _ p).2)) _ lim
  filter_upwards [tail,cutoff_top.eventually_ge_atTop (1:ℕ)] with p bound j1
  apply bound.trans_eq
  have jp : 0<(J p:ℝ) := by exact_mod_cast (show 0<J p by omega)
  let v := r γ c (-1) p
  change 166/((J p:ℝ)^2*(exp (-v)-exp (-v)/2)^2)+16/(J p:ℝ)^6=
    664*(exp (2*v)/(J p:ℝ)^2)+16*(1/(J p:ℝ))^6
  rw [show 2*v=v+v by ring,exp_add,exp_neg]
  field_simp [ne_of_gt (exp_pos v)];ring

theorem critical {c : ℝ} (large : log 8<c) :
    Tendsto (selected 1 c (halfCentre 1 c)) atTop (𝓝 1) := by
  apply success (a:=exp (-c)) le_rfl
  · simpa only [r,rpow_one] using intensity_ratio 1 c (-1)
  · have strong := exp_lt_exp.mpr large
    rw [exp_log (by norm_num : (0:ℝ)<8)] at strong
    rw [exp_neg];exact (mul_inv_lt_iff₀ (exp_pos c)).mpr (by simpa using strong)

theorem subcritical {γ : ℝ} (range : γ<1) (c : ℝ) :
    Tendsto (selected γ c (halfCentre γ c)) atTop (𝓝 1) :=
  success range.le (sublog range c (-1)) (by norm_num)

#print axioms critical
#print axioms subcritical

end Green39AdaptiveSlopeWindow
