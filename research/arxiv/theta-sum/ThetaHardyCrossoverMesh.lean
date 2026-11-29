import ThetaHardyCrossoverPrimitive
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! Trapezoid-free uniform control of the odd-denominator quadrature and its fixed-mesh limit. -/
noncomputable section
open Filter Topology Finset Real Set
namespace Arxiv.«2501.03234».ThetaHardyCrossoverMesh
open ThetaHardyCrossoverPrimitive

lemma base {d x : ℝ} (hd : 0<d) (hx : 1≤x) : 0≤1-x^(-d) ∧ 1-x^(-d)<1 := by
  exact ⟨sub_nonneg.mpr (rpow_le_one_of_one_le_of_nonpos hx (by linarith)),
    sub_lt_self _ (rpow_pos_of_pos (zero_lt_one.trans_le hx) _)⟩

lemma bounded (k : ℕ) {d x : ℝ} (hd : 0<d) (hx : 1≤x) : 0≤density k d x ∧ density k d x≤1/x := by
  obtain ⟨h,h'⟩ := base hd hx
  have xx : 0<x := zero_lt_one.trans_le hx
  exact ⟨div_nonneg (sub_nonneg.mpr (pow_le_one₀ h h'.le)) xx.le,
    div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg h _)) xx.le⟩

theorem step (k : ℕ) {d x : ℝ} (hd : 0<d) (hx : 1≤x) :
    density k d (x+2)≤(primitive k d (x+2)-primitive k d x)/2 ∧
    (primitive k d (x+2)-primitive k d x)/2≤density k d x := by
  have hx0 := zero_lt_one.trans_le hx
  have hc : ContinuousOn (primitive k d) (Icc x (x+2)) :=
    fun z hz => (derivative k hd (hx0.trans_le hz.1)).continuousAt.continuousWithinAt
  obtain ⟨z,hz,H⟩ := exists_hasDerivAt_eq_slope (primitive k d) (density k d) (by linarith : x<x+2)
    hc (fun y hy => derivative k hd (hx0.trans hy.1))
  rw [show x+2-x=2 by ring] at H
  have h1 : z∈Ici (1:ℝ) := hx.trans hz.1.le
  rw [←H]
  exact ⟨antitone k hd h1 (show 1≤x+2 by linarith) hz.2.le,antitone k hd hx h1 hz.1.le⟩

theorem density_limit {d x : ℝ} (hd : 0<d) (hx : 1≤x) :
    Tendsto (fun k => density k d x) atTop (𝓝 (1/x)) := by
  obtain ⟨h,h'⟩ := base hd hx
  simpa only [density,sub_zero] using ((tendsto_pow_atTop_nhds_zero_of_lt_one h h').const_sub 1).div_const x

theorem primitive_limit {d x : ℝ} (hd : 0<d) (hx : 1≤x) :
    Tendsto (fun k => primitive k d x) atTop (𝓝 (log x)) := by
  obtain ⟨h,h'⟩ := base hd hx
  have H := (hasSum_pow_div_log_of_abs_lt_one (by rwa [abs_of_nonneg h])).tendsto_sum_nat.div_const d
  rw [show 1-(1-x^(-d))=x^(-d) by ring,log_rpow (zero_lt_one.trans_le hx),
    show -(-d*log x)/d=log x by field_simp] at H
  apply H.congr'
  filter_upwards with k
  unfold primitive
  simp only [div_eq_mul_inv,sum_mul,Nat.cast_add,Nat.cast_one,mul_inv_rev,mul_assoc]
  apply sum_congr rfl
  intro j _
  ring

#print axioms step
#print axioms density_limit
#print axioms primitive_limit
end Arxiv.«2501.03234».ThetaHardyCrossoverMesh
