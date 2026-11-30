import ThetaHardyRapidFourierMoments
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Analysis.Fourier.FourierTransformDeriv

/-! Identify the Fourier transform of the Radon–Nikodym density in mathlib's normalization. -/
noncomputable section
open MeasureTheory MeasureTheory.Measure Real Filter FourierTransform
open scoped FourierTransform ContDiff
namespace Arxiv.«2501.03234».ThetaHardyDensitySpectrum
open ThetaHardyRapidFourierMoments

def initial (μ : Measure ℝ) (x : ℝ) : ℂ := ((μ.rnDeriv volume x).toReal:ℂ)

theorem integrable (μ : Measure ℝ) [IsFiniteMeasure μ] (hac : μ≪volume) : Integrable (initial μ) := by
  have h := (integrable_rnDeriv_smul_iff (f:=fun _ : ℝ => (1:ℂ)) hac).mpr (integrable_const _)
  change Integrable (fun x : ℝ => ((μ.rnDeriv volume x).toReal:ℂ)) volume
  simpa only [Complex.real_smul,mul_one] using h

theorem transform (μ : Measure ℝ) [IsFiniteMeasure μ] (hac : μ≪volume) (w : ℝ) :
    𝓕 (initial μ) w=charFun μ (-(2*π*w)) := by
  rw [fourier_real_eq_integral_exp_smul,charFun_apply_real,←integral_rnDeriv_smul (ν:=volume) hac]
  apply integral_congr_ae (Eventually.of_forall (fun x => ?_))
  simp only [smul_eq_mul,Complex.real_smul,initial,Complex.ofReal_neg,Complex.ofReal_mul,Complex.ofReal_ofNat]
  ring_nf

theorem smooth (μ : Measure ℝ) [IsFiniteMeasure μ] (hac : μ≪volume) {a c : ℝ}
    (ha : 0<a) (hc : 0<c) (H : ∀ᶠ t : ℝ in atTop, ‖charFun μ t‖≤exp (-c*(t^a/log t))) :
    Integrable (𝓕 (initial μ)) ∧ ContDiff ℝ ∞ (𝓕⁻ (𝓕 (initial μ))) := by
  have P := integrable_moments μ ha hc (k:=2*π) (by positivity) H
  have moments (n : ℕ) : Integrable (fun x : ℝ => ‖x‖^n*‖𝓕 (initial μ) x‖) := by
    simpa only [transform _ hac,charFun_neg,Complex.norm_conj] using P n
  have hi : Integrable (𝓕 (initial μ)) := by
    have cont : Continuous (𝓕 (initial μ)) := VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ (integrable μ hac)
    apply (integrable_norm_iff cont.aestronglyMeasurable).mp
    simpa only [pow_zero,one_mul] using moments 0
  have C : ContDiff ℝ ∞ (𝓕 (𝓕 (initial μ))) := Real.contDiff_fourier (fun n _ => moments n)
  have eq : 𝓕⁻ (𝓕 (initial μ))=(𝓕 (𝓕 (initial μ))) ∘ (fun x : ℝ => -x) :=
    funext (Real.fourierInv_eq_fourier_neg _)
  exact ⟨hi,eq ▸ C.comp contDiff_neg⟩

#print axioms transform
#print axioms smooth
end Arxiv.«2501.03234».ThetaHardyDensitySpectrum
