import Green40CoveringParameterFloor
import Green40ShapiroEnvelopeExpansion

/-! # Optimizing Shapiro's two-block bound through the term of order R -/

open Filter Topology Real Green40 Green40CoveringRadiusEnvelope Green40ShapiroCoveringBound
  Green40CoveringParameterFloor Green40ShapiroEnvelopeExpansion
open scoped ENNReal

namespace Green40OptimizedCoveringBound

def values (R : ℕ) : Set ℝ := {v | ∃ x y : ℝ, 0<x ∧ 1<y ∧ exp (-x)*y^R<1 ∧ bound R x y=v}

noncomputable def best (R : ℕ) := sInf (values R)

private theorem positive_values (R : ℕ) : BddBelow (values R) := by
  refine ⟨0,?_⟩
  rintro _ ⟨x,y,hx,hy,con,rfl⟩
  unfold bound
  exact div_nonneg (mul_nonneg hx.le (pow_nonneg (div_nonneg (by linarith) (by linarith)) _))
    (sub_nonneg.mpr con.le)

theorem finite_upper {R : ℕ} (hr : 1<R) : best R ≤ envelope R := by
  obtain ⟨x,y,hx,hy,con,upper⟩ := parameter_witness hr
  exact (csInf_le (positive_values R) (show bound R x y ∈ values R from ⟨x,y,hx,hy,con,rfl⟩)).trans upper

private theorem gap_eventually : ∀ᶠ r : ℝ in atTop, 0<leading r+1 ∧
    leading r+1 ≤ 2*(log r-log (leading r+1)) := by
  let T := fun r : ℝ => leading r+1
  have lpos : ∀ᶠ r : ℝ in atTop, 0<log r := (eventually_gt_atTop 1).mono fun _ hr => log_pos hr
  have inv : Tendsto (fun r : ℝ => 1/log r) atTop (𝓝 0) := by
    simpa only [one_div, Pi.inv_def] using tendsto_log_atTop.inv_tendsto_atTop
  have scale : Tendsto (fun r : ℝ => T r/log r) atTop (𝓝 1) := by
    simpa only [T,add_div,add_zero] using leading_ratio.add inv
  have up : Tendsto T atTop atTop := by
    apply (Tendsto.pos_mul_atTop (by norm_num : (0:ℝ)<1) scale tendsto_log_atTop).congr'
    filter_upwards [lpos] with r hr
    exact div_mul_cancel₀ _ hr.ne'
  have term : Tendsto (fun r : ℝ => log (T r)/log r) atTop (𝓝 0) := by
    have lim := (isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp up).mul scale
    rw [zero_mul] at lim
    apply lim.congr'
    filter_upwards [up.eventually_gt_atTop 0,lpos] with r hp hq
    change log (T r)/T r*(T r/log r)=_
    field_simp
  have gaplim : Tendsto (fun r : ℝ => 2*(log r-log (T r))/log r) atTop (𝓝 2) := by
    have h := ((tendsto_const_nhds (x:=(1:ℝ))).sub term).const_mul 2
    rw [sub_zero,mul_one] at h
    apply h.congr'
    filter_upwards [lpos] with r hr
    field_simp
  filter_upwards [up.eventually_gt_atTop 0,scale.eventually_lt gaplim (by norm_num),lpos] with r hp hq hl
  exact ⟨hp,((div_lt_div_iff_of_pos_right hl).mp hq).le⟩

theorem optimized_expansion : Tendsto (fun R : ℕ => best R/R-leading R) atTop (𝓝 1) := by
  have gaps := (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually gap_eventually
  have lower : ∀ᶠ R : ℕ in atTop, 1 ≤ best R/R-leading R := by
    filter_upwards [gaps,eventually_ge_atTop (2:ℕ)] with R g hR
    have hr : 1<R := by omega
    obtain ⟨x,y,hx,hy,con,_⟩ := parameter_witness hr
    have ne : (values R).Nonempty := ⟨_,x,y,hx,hy,con,rfl⟩
    have small : (R:ℝ)*(leading R+1) ≤ best R := by
      apply le_csInf ne
      rintro _ ⟨a,b,_,hb,hcon,rfl⟩
      exact parameter_floor hr hb hcon g.1 g.2
    have rp : 0<(R:ℝ) := by positivity
    have h := (le_div_iff₀ rp).mpr ((mul_comm _ _).le.trans small)
    linarith
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (additive_expansion.comp (tendsto_natCast_atTop_atTop (R:=ℝ))) lower
  filter_upwards [eventually_ge_atTop (2:ℕ)] with R hR
  exact sub_le_sub_right (div_le_div_of_nonneg_right (finite_upper (by omega)) (Nat.cast_nonneg _)) _

theorem green_bounds {ε : ℝ} (he : 0<ε) : ∀ᶠ R : ℕ in atTop,
    f_tilde R ≤ ENNReal.ofReal ((R:ℝ)*(log R+log (log R)+1+ε)) ∧
    limsup (fun n => minDensityFinset n R) atTop ≤
      ENNReal.ofReal ((R:ℝ)*(log R+log (log R)+1+ε)) := by
  have u := (additive_expansion.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_lt_const
    (lt_add_of_pos_right _ he)
  filter_upwards [u,eventually_ge_atTop (2:ℕ)] with R hu hR
  change envelope R/R-(log R+log (log R)) < 1+ε at hu
  have rp : 0<(R:ℝ) := by positivity
  have hr : 1<R := by omega
  have budget : envelope R ≤ (R:ℝ)*(log R+log (log R)+1+ε) := by
    rw [mul_comm,←div_le_iff₀ rp]
    linarith
  exact ⟨(liminf_envelope hr).trans (ENNReal.ofReal_le_ofReal budget),
    (envelope_bound hr).trans (ENNReal.ofReal_le_ofReal budget)⟩

theorem all_long_lengths {ε : ℝ} (he : 0<ε) : ∀ᶠ R : ℕ in atTop, ∀ᶠ n : ℕ in atTop,
    ∃ C : Finset (𝔽₂ n), IsCoveringFinset n R C ∧
      (C.card : ℝ≥0∞)*Nat.card (hammingBall n R)/(2:ℝ≥0∞)^n <
        ENNReal.ofReal ((R:ℝ)*(log R+log (log R)+1+ε)) := by
  have big : ∀ᶠ R : ℕ in atTop, 1 < log (R:ℝ) :=
    (tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))).eventually_gt_atTop 1
  filter_upwards [green_bounds (half_pos he),big,eventually_ge_atTop (2:ℕ)] with R hR large h
  have rp : 0<(R:ℝ) := by positivity
  have lg := log_pos large
  have inc : ENNReal.ofReal ((R:ℝ)*(log R+log (log R)+1+ε/2)) <
      ENNReal.ofReal ((R:ℝ)*(log R+log (log R)+1+ε)) := by
    exact (ENNReal.ofReal_lt_ofReal_iff (mul_pos rp (by linarith))).mpr
      (mul_lt_mul_of_pos_left (by linarith) rp)
  filter_upwards [eventually_lt_of_limsup_lt (hR.2.trans_lt inc)] with n hn
  obtain ⟨C,hc,card⟩ := Green40ArbitraryCoverMinimum.attained R n
  refine ⟨C,hc,?_⟩
  simpa only [card,Green40ArbitraryCoverMinimum.density_at_minimum,Green40BallVolumeGrowth.vol] using hn

#print axioms all_long_lengths
#print axioms finite_upper
#print axioms optimized_expansion
#print axioms green_bounds

end Green40OptimizedCoveringBound
