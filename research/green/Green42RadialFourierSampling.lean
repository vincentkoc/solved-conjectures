import Green42RealRadialTransform
import Green42PositiveSpectralKernels
import Green42ContinuousTentEstimate

/-! Inversion identifies every sampling matrix of an even real function with a positive spectral integral. -/

open MeasureTheory Filter Finset Green42RealRadialTransform Green42GridIntegralLimit
open Green42ContinuousTentEstimate Green42FiniteToeplitzCertificate
open scoped ComplexConjugate FourierTransform

namespace Green42RadialFourierSampling

theorem distance_value (f : ℝ → ℝ) (hf : f.Even) (N i j : ℕ) :
    f (point N (Nat.dist i j))=f (point N i-point N j) := by
  rcases le_total i j with h|h
  · rw [Nat.dist_eq_sub_of_le h]
    have p : point N (j-i)= -(point N i-point N j) := by
      simp only [point,Nat.cast_sub h]
      ring
    rw [p,hf _]
  · rw [Nat.dist_eq_sub_of_le_right h]
    congr 1
    simp only [point,Nat.cast_sub h]
    ring

theorem positive (f : ℝ → ℝ) (hf : Continuous f) (even : f.Even)
    (hI : Integrable (complexify f)) (hF : Integrable (𝓕 (complexify f)))
    (nonneg : ∀ w, 0 ≤ density f w) : positiveSamples f := by
  intro N _ L
  let loc (i : Fin L) := point N i.val
  let z (w : ℝ) (i : Fin L) := phase w (loc i)
  have pair (i j : Fin L) (w : ℝ) : (phase w (loc i-loc j)).re =
      (z w i).re*(z w j).re+(z w i).im*(z w j).im := by
    simp [phase_sub,z,Complex.mul_re]
  have di : Integrable (density f) := hF.re
  apply Green42PositiveSpectralKernels.from_integral (density f) (fun w i => (z w i).re)
    (fun w i => (z w i).im) nonneg
  · intro i j
    have h := (integrable_phase _ di (loc i-loc j)).re
    change Integrable (fun w => (phase w (loc i-loc j)*(density f w:ℂ)).re) at h
    simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,pair,
      mul_comm (density f _) _] using h
  · intro i j
    rw [matrix,distance_value f even,inversion f hf even hI hF]
    exact integral_congr_ae (ae_of_all _ fun w => by
      change (phase w (loc i-loc j)).re*density f w=_
      rw [pair,mul_comm])

end Green42RadialFourierSampling
