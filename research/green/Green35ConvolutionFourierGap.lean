import Green35SemicircleFourierWitness
import FormalConjectures.GreensOpenProblems.«35»

/-! A Fourier coefficient of the actual self-convolution in Green 35. -/

namespace Green35ConvolutionFourierGap

open MeasureTheory Real FourierTransform Green35SemicircleFourierWitness Green35SemicircleDualPolynomial
open scoped Convolution ENNReal Pointwise

noncomputable def law (f : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity (fun x => ENNReal.ofReal (f x))

theorem probability {f : ℝ → ℝ} (hi : Integrable f) (hf : ∀ x, 0 ≤ f x) (mass : ∫ x, f x = 1) :
    IsProbabilityMeasure (law f) := by
  refine ⟨?_⟩
  rw [law, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall hf), mass]
  norm_num

theorem unitsupport {f : ℝ → ℝ} (hf : Green35.IsUnitIntervalDensity f) :
    ∀ᵐ x ∂law f, x ∈ Set.Icc (0:ℝ) 1 := by
  apply (ae_withDensity_iff' hf.1.aestronglyMeasurable.aemeasurable.ennreal_ofReal).mpr
  exact Filter.Eventually.of_forall fun x hx => hf.2.2.1 (by
    intro hzero
    exact hx (by simp [hzero]))

theorem real_fourier {f : ℝ → ℝ} (hi : Integrable f) (hf : ∀ x, 0 ≤ f x) (w : ℝ) :
    𝓕 (fun x => (f x : ℂ)) w = charFun (law f) (-2*π*w) := by
  rw [Real.fourier_real_eq_integral_exp_smul, charFun_apply_real, law,
    integral_withDensity_eq_integral_toReal_smul₀ hi.aestronglyMeasurable.aemeasurable.ennreal_ofReal
      (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _]
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro x
  dsimp only
  rw [ENNReal.toReal_ofReal (hf x), Complex.real_smul, smul_eq_mul, mul_comm (f x : ℂ)]
  congr 2
  push_cast
  ring

theorem convolution_complex (f : ℝ → ℝ) : (fun x => ((f ⋆ f) x : ℂ)) =
    ((fun x => (f x : ℂ)) ⋆[ContinuousLinearMap.mul ℂ ℂ] (fun x => (f x : ℂ))) := by
  funext x
  change (↑(∫ t, f t * f (x-t)) : ℂ) = ∫ t, (f t : ℂ) * (f (x-t) : ℂ)
  rw [← integral_complex_ofReal]
  simp only [Complex.ofReal_mul]

theorem convolution_integrable {f : ℝ → ℝ} (hi : Integrable f) : Integrable (f ⋆ f) :=
  hi.integrable_convolution _ hi

theorem convolution_nonneg {f : ℝ → ℝ} (hf : ∀ x, 0 ≤ f x) (x : ℝ) : 0 ≤ (f ⋆ f) x :=
  integral_nonneg fun t => mul_nonneg (hf t) (hf (x-t))

theorem convolution_mass {f : ℝ → ℝ} (hf : Green35.IsUnitIntervalDensity f) :
    ∫ x, (f ⋆ f) x = 1 := by
  rw [integral_convolution _ hf.1 hf.1, hf.2.2.2]
  simp

theorem convolution_support {f : ℝ → ℝ} (hf : Green35.IsUnitIntervalDensity f) :
    Function.support (f ⋆ f) ⊆ Set.Icc (0:ℝ) 2 := by
  intro x hx
  obtain ⟨a,ha,b,hb,rfl⟩ := support_convolution_subset (ContinuousLinearMap.lsmul ℝ ℝ) hx
  obtain ⟨ha₁,ha₂⟩ := hf.2.2.1 ha
  obtain ⟨hb₁,hb₂⟩ := hf.2.2.1 hb
  constructor <;> linarith

theorem witness {f : ℝ → ℝ} (hf : Green35.IsUnitIntervalDensity f) :
    ∃ k ∈ ({1,2,4} : Finset ℕ), bias^2 ≤ ‖charFun (law (f ⋆ f)) (π*k)‖ := by
  have : IsProbabilityMeasure (law f) := probability hf.1 hf.2.1 hf.2.2.2
  obtain ⟨k,hk,hl⟩ := interval_witness (law f) (unitsupport hf)
  have hi : Integrable (fun x => (f x : ℂ)) := hf.1.ofReal
  have hid := Real.fourier_mul_convolution_eq hi hi (-(k:ℝ)/2)
  rw [← convolution_complex, real_fourier (convolution_integrable hf.1) (convolution_nonneg hf.2.1),
    real_fourier hf.1 hf.2.1, show -2*π*(-(k:ℝ)/2) = π*k by ring] at hid
  refine ⟨k,hk,?_⟩
  rw [hid, norm_mul, ← sq]
  exact pow_le_pow_left₀ positive.le hl _

end Green35ConvolutionFourierGap
