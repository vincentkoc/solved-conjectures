import ThetaUniformNumeratorColumns

/-! Numerator height available after summing the dyadic discrepancy of one column. -/
namespace Arxiv.«2501.03234».ThetaNumeratorHeightScale
open Real Filter ThetaUniformNumeratorColumns
noncomputable section

def reach (p : ℕ) := (log (p:ℝ))^(1/3:ℝ)/(log (log (p:ℝ)))^(8/3:ℝ)

theorem positive : ∀ᶠ p : ℕ in atTop,0<cost p ∧ 0<reach p ∧ reach p*cost p=log (p:ℝ) := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [ht.eventually_gt_atTop 1] with p hl
  change 1<log (p:ℝ) at hl
  let u := log (p:ℝ)
  have hu : 1<u := hl
  have hh : 0<log u := log_pos hu
  have hu' : 0<u := by linarith
  change 0<u^(2/3:ℝ)*(log u)^(8/3:ℝ) ∧ 0<u^(1/3:ℝ)/(log u)^(8/3:ℝ) ∧
    u^(1/3:ℝ)/(log u)^(8/3:ℝ)*(u^(2/3:ℝ)*(log u)^(8/3:ℝ))=u
  refine ⟨by positivity,by positivity,?_⟩
  have hn := (rpow_pos_of_pos hh (8/3:ℝ)).ne'
  field_simp
  rw [←rpow_add hu'];norm_num

theorem dominates {b : ℝ} (hb : b<1/3) {c : ℝ} (hc : 0<c) :
    ∀ᶠ p : ℕ in atTop, (log (p:ℝ))^b≤c*reach p := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have h := ht.eventually ((isLittleO_log_rpow_rpow_atTop (8/3:ℝ) (sub_pos.mpr hb)).bound hc)
  filter_upwards [h,ht.eventually_gt_atTop 1] with p h hl
  let u := log (p:ℝ)
  change 1<u at hl
  have hu : 0<u := by linarith
  have hv : 0<log u := log_pos hl
  change ‖(log u)^(8/3:ℝ)‖≤c*‖u^(1/3-b)‖ at h
  rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (rpow_pos_of_pos hv _),
    abs_of_pos (rpow_pos_of_pos hu _)] at h
  change u^b≤c*(u^(1/3:ℝ)/(log u)^(8/3:ℝ))
  rw [←mul_div_assoc,le_div_iff₀ (rpow_pos_of_pos hv _)]
  apply (mul_le_mul_of_nonneg_left h (rpow_nonneg hu.le b)).trans_eq
  rw [mul_left_comm,←rpow_add hu,add_sub_cancel]

theorem top : Tendsto reach atTop atTop := by
  have ht := tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  rw [tendsto_atTop]
  intro b
  filter_upwards [dominates (b:=1/6) (c:=1) (by norm_num) (by norm_num),
    ((tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/6)).comp ht).eventually_ge_atTop b] with p h hh
  change b≤(log (p:ℝ))^(1/6:ℝ) at hh
  linarith only [h,hh]

#print axioms positive
#print axioms dominates
#print axioms top
end
end Arxiv.«2501.03234».ThetaNumeratorHeightScale
