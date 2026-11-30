import FisherProductInformation
import FisherScalarGaussian

/-! The physical heat flow and Fisher information of one Gaussian coordinate. -/

open MeasureTheory Real
open scoped ContDiff

namespace Arxiv.«2605.18081».GaussianPadding

noncomputable def oneIso : E 1 ≃ₗᵢ[ℝ] ℝ where
  toLinearEquiv := (PiLp.equivOfUnique 2 ℝ (fun _ : Fin 1 => ℝ)).toLinearEquiv
  norm_map' x := by
    change ‖x 0‖ = ‖x‖
    simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem one_integral (f : ℝ → ℝ) : (∫ y, f (oneIso y)) = ∫ z, f z :=
  oneIso.measurePreserving.integral_comp oneIso.toMeasurableEquiv.measurableEmbedding f

noncomputable def gauss (v : ℝ) (x : E 1) := phi v (oneIso x)

theorem gauss_mass {v : ℝ} (hv : 0 < v) : ∫ x, gauss v x = 1 :=
  (one_integral (phi v)).trans (mass_phi hv)

theorem gauss_smooth (v : ℝ) : ContDiff ℝ ∞ (gauss v) := by
  unfold gauss phi
  fun_prop

theorem gauss_weak {v : ℝ} (hv : 0 < v)
    (ef : Integrable (energy (gauss v))) : IsWeaklyAdmissible (gauss v) :=
  ⟨gauss_smooth v,fun _ => phi_pos hv _,gauss_mass hv,ef⟩

theorem heat_gauss {v t : ℝ} (hv : 0 < v) (ht : 0 < t) :
    heatFlow (gauss v) t = gauss (v+t) := by
  funext x
  have pref : (2*π*t)^(-(1:ℝ)/2) = (√(2*π*t))⁻¹ := by
    rw [neg_div, Real.rpow_neg (by positivity), Real.sqrt_eq_rpow]
  have dist (y : E 1) : ‖x-y‖^2 = (oneIso x-oneIso y)^2 := by
    rw [← oneIso.norm_map (x-y), map_sub, Real.norm_eq_abs, sq_abs]
  unfold heatFlow
  push_cast
  simp_rw [pref, dist]
  exact (one_integral
    (fun z => phi v z * phi t (oneIso x-z))).trans (phi_convolution hv ht _)

private theorem deriv_log_phi {v : ℝ} (hv : 0 < v) (x : ℝ) :
    HasDerivAt (fun y => log (phi v y)) (-x/v) x := by
  have formula : (fun y => log (phi v y)) =
      fun y => log (√(2*π*v))⁻¹ + -(y^2)/(2*v) := by
    funext y
    rw [phi, log_mul (by positivity) (by positivity), log_exp]
  rw [formula]
  have D := ((hasDerivAt_const x (log (√(2*π*v))⁻¹)).add
    (((hasDerivAt_id x).pow 2).neg.div_const (2*v)))
  apply D.congr_deriv
  simp
  field_simp

theorem energy_gauss {v : ℝ} (hv : 0 < v) (x : E 1) :
    energy (gauss v) x = (phi v (oneIso x)*(oneIso x)^2)/v^2 := by
  have h := (deriv_log_phi hv (oneIso x)).hasFDerivAt.comp x
    oneIso.toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt
  have D : fderiv ℝ (fun y => log (gauss v y)) x =
      ((1 : ℝ →L[ℝ] ℝ).smulRight (-oneIso x/v)).comp
        oneIso.toContinuousLinearEquiv.toContinuousLinearMap := h.fderiv
  rw [energy, D, ContinuousLinearMap.opNorm_comp_linearIsometryEquiv,
    ContinuousLinearMap.norm_smulRight_apply]
  rw [norm_one, one_mul, norm_div, norm_neg, Real.norm_eq_abs, div_pow, sq_abs]
  change _ = (gauss v x * (oneIso x)^2)/v^2
  rw [Real.norm_eq_abs, sq_abs]
  ring

theorem fisher_gauss {v : ℝ} (hv : 0 < v) : fisherInformation (gauss v) = 1/v := by
  change (∫ x, energy (gauss v) x) = _
  simp_rw [energy_gauss hv]
  rw [integral_div]
  rw [one_integral (fun z => phi v z*z^2), second_phi hv]
  field_simp

theorem weak_gauss {v : ℝ} (hv : 0 < v) : IsWeaklyAdmissible (gauss v) := by
  apply gauss_weak hv
  by_contra bad
  have z := integral_undef bad
  change fisherInformation (gauss v)=0 at z
  rw [fisher_gauss hv] at z
  exact (one_div_pos.mpr hv).ne' z

#print axioms Arxiv.«2605.18081».GaussianPadding.heat_gauss
#print axioms Arxiv.«2605.18081».GaussianPadding.fisher_gauss
#print axioms Arxiv.«2605.18081».GaussianPadding.weak_gauss

end Arxiv.«2605.18081».GaussianPadding
