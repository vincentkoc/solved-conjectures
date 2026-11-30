import Green39AbsoluteGapIntensity
import Green39AdaptiveSlopeWindow

/-! # Relative concentration of the directional success fraction -/

open Real Filter Topology Green39PrimeAffineThreshold Green39PrimeGapIntensity
open Green39PrimeDirectionTails Green39ProgressionSlopeLimit Green39CouponWindowScale
open Green39EighthRootSlope Green39AbsoluteGapIntensity

namespace Green39RelativeDirectionFrequency

noncomputable def scale (c : ℝ) (p : Prime) : ℝ := exp (exp (-c)*log (K p))

theorem scale_pos (c : ℝ) (p : Prime) : 0<scale c p := exp_pos _

theorem scale_top (c : ℝ) : Tendsto (scale c) atTop atTop :=
  tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop (exp_pos _) (log_top.comp sample_top))

theorem centred (c z : ℝ) :
    Tendsto (fun p : Prime => scale c p*centre 1 c z p) atTop (𝓝 1) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp (accurate c z).neg
  simp only [neg_zero,exp_zero] at h
  apply h.congr
  intro p
  change exp (-(r 1 c z p-exp (-c)*log (K p)))=exp (exp (-c)*log (K p))*exp (-r 1 c z p)
  rw [←exp_add];congr 1;ring

theorem fluctuation {c : ℝ} (small : 8*exp (-c)<1) :
    Tendsto (fun p : Prime => (scale c p)^2/(J p:ℝ)^2) atTop (𝓝 0) := by
  have slope := log_ratio.const_mul (exp (-c))
  have h : Tendsto (fun p : Prime => exp (-c)*log (K p)/log (J p)) atTop (𝓝 (exp (-c)*8)) :=
    slope.congr (fun _ => by ring)
  have decay' := decay h (by linarith only [small])
  apply decay'.congr
  intro p
  change exp (2*(exp (-c)*log (K p)))/(J p:ℝ)^2=(exp (exp (-c)*log (K p)))^2/(J p:ℝ)^2
  rw [two_mul,exp_add,pow_two (exp _)]

theorem remainder {c : ℝ} (small : 8*exp (-c)<1) {f : Prime → ℝ} {b : ℝ}
    (limit : Tendsto (fun p => scale c p*f p) atTop (𝓝 b)) (nz : b≠0) :
    Tendsto (fun p => 166/((J p:ℝ)^2*(f p)^2)+16/(J p:ℝ)^6) atTop (𝓝 0) := by
  have inv := tendsto_const_nhds.div_atTop (a:=(1:ℝ))
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).comp cutoff_top)
  have h := (((fluctuation small).const_mul 166).div (limit.pow 2) (pow_ne_zero 2 nz)).add ((inv.pow 6).const_mul 16)
  simp only [mul_zero,zero_div,zero_pow (by decide : 6≠0),add_zero] at h
  apply h.congr
  intro p
  change 166*((scale c p)^2/(J p:ℝ)^2)/(scale c p*f p)^2+16*(1/(J p:ℝ))^6=_
  rw [mul_pow,div_mul_eq_div_div]
  field_simp [(scale_pos c p).ne']

theorem lower {c : ℝ} (small : 8*exp (-c)<1) {t : ℝ} (lt : t<1) :
    Tendsto (selected 1 c (fun p => t/scale c p)) atTop (𝓝 1) := by
  have ctr := centred c (-1)
  have sep : ∀ᶠ p : Prime in atTop,t/scale c p<centre 1 c (-1) p := by
    filter_upwards [ctr.eventually_const_lt lt] with p h
    exact (div_lt_iff₀ (scale_pos c p)).mpr (by simpa only [mul_comm] using h)
  have gap : Tendsto (fun p : Prime => scale c p*(centre 1 c (-1) p-t/scale c p)) atTop (𝓝 (1-t)) := by
    apply (ctr.sub_const t).congr;intro p;field_simp [(scale_pos c p).ne']
  apply complement_limit
  exact squeeze_zero' (Eventually.of_forall (fun p => sub_nonneg.mpr (unit 1 c _ p).2))
    (lower_tail le_rfl c _ sep) (remainder small gap (sub_pos.mpr lt).ne')

theorem upper {c : ℝ} (small : 8*exp (-c)<1) {t : ℝ} (lt : 1<t) :
    Tendsto (selected 1 c (fun p => t/scale c p)) atTop (𝓝 0) := by
  have ctr := centred c 1
  have sep : ∀ᶠ p : Prime in atTop,centre 1 c 1 p<t/scale c p := by
    filter_upwards [ctr.eventually_lt_const lt] with p h
    exact (lt_div_iff₀ (scale_pos c p)).mpr (by simpa only [mul_comm] using h)
  have gap : Tendsto (fun p : Prime => scale c p*(t/scale c p-centre 1 c 1 p)) atTop (𝓝 (t-1)) := by
    apply (tendsto_const_nhds.sub ctr).congr;intro p;field_simp [(scale_pos c p).ne']
  exact squeeze_zero' (Eventually.of_forall (fun p => (unit 1 c _ p).1))
    (upper_tail le_rfl c _ sep) (remainder small gap (sub_pos.mpr lt).ne')

#print axioms lower
#print axioms upper

end Green39RelativeDirectionFrequency
