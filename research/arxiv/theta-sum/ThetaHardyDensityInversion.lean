import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-! Almost-everywhere Fourier inversion for an integrable density with integrable transform. -/
noncomputable section
open MeasureTheory Real Filter FourierTransform
open scoped FourierTransform RealInnerProductSpace SchwartzMap ContDiff
namespace Arxiv.«2501.03234».ThetaHardyDensityInversion

lemma swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x,𝓕 f x*g x)=∫ x,f x*𝓕 g x := by
  simpa using! VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ) (L:=innerₗ ℝ)
    continuous_fourierChar continuous_inner hf hg

lemma inverse_swap {f g : ℝ → ℂ} (hf : Integrable f) (hg : Integrable g) :
    (∫ x,𝓕⁻ f x*g x)=∫ x,f x*𝓕⁻ g x := by
  have negC : Continuous (fun z : ℝ×ℝ => -inner ℝ z.1 z.2) := continuous_inner.neg
  have flip : (-innerₗ ℝ).flip=(-innerₗ ℝ : ℝ →ₗ[ℝ] ℝ →ₗ[ℝ] ℝ) := by ext <;> simp
  have h := VectorFourier.integral_bilin_fourierIntegral_eq_flip (ContinuousLinearMap.mul ℂ ℂ) (L:=-innerₗ ℝ)
    continuous_fourierChar negC hf hg
  rw [flip] at h
  exact h

theorem invert {f : ℝ → ℂ} (hf : Integrable f) (hF : Integrable (𝓕 f)) :
    f=ᵐ[volume]𝓕⁻ (𝓕 f) := by
  have C : Continuous (𝓕⁻ (𝓕 f)) := VectorFourier.fourierIntegral_continuous continuous_fourierChar
    (show Continuous (fun z : ℝ×ℝ => -inner ℝ z.1 z.2) from continuous_inner.neg) hF
  apply ae_eq_of_integral_contDiff_smul_eq hf.locallyIntegrable C.locallyIntegrable
  intro g gs gc
  have supp : HasCompactSupport (Complex.ofRealCLM ∘ g) := gc.comp_left rfl
  have smooth : ContDiff ℝ ∞ (Complex.ofRealCLM ∘ g) := by fun_prop
  let ψ := supp.toSchwartzMap smooth
  let h : 𝓢(ℝ,ℂ) := 𝓕⁻ ψ
  have inv : 𝓕 (h : ℝ → ℂ)=(ψ : ℝ → ℂ) := by
    rw [←SchwartzMap.fourier_coe]
    exact congrArg (fun v : 𝓢(ℝ,ℂ) => (v : ℝ → ℂ)) (FourierTransform.fourier_fourierInv_eq ψ)
  have A := swap h.integrable hf
  rw [inv] at A
  have B := inverse_swap ψ.integrable hF
  change (∫ x,ψ x*f x)=∫ x,ψ x*𝓕⁻ (𝓕 f) x
  apply A.trans
  simpa only [h,SchwartzMap.fourierInv_coe] using B

#print axioms invert
end Arxiv.«2501.03234».ThetaHardyDensityInversion
