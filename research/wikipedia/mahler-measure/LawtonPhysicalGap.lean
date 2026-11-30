import LawtonPolynomialFrequencies
import LawtonMatchedLogMoments
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.Algebra.MvPolynomial

/-! An explicit error for the physical Mahler integrals in the absence of torus zeros. -/

open MeasureTheory Finset Complex MvPolynomial

namespace MultivariableMahlerMeasure.Quantitative

variable {n : ℕ}

private noncomputable def energy (P : MvPolynomial (Fin n) ℂ) (θ : Fin n → ℝ) : ℝ :=
  ‖eval (torusPoint θ) P‖^2

private theorem energy_continuous (P : MvPolynomial (Fin n) ℂ) : Continuous (energy P) := by
  have ht : Continuous (torusPoint (n := n)) := by unfold torusPoint; fun_prop
  exact ((P.continuous_eval.comp ht).norm).pow 2

private theorem centered_band (P : MvPolynomial (Fin n) ℂ) {D : ℕ}
    (width : SupportWidth P D) (c : ℝ) :
    Band D (fun θ => ((1-energy P θ/c : ℝ):ℂ)) := by
  have h := (Band.const (n := n) D 1).add ((norm_sq_band P width).scale (-(c:ℂ)⁻¹))
  convert h using 1
  funext θ
  simp [energy,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem original_log_gap (P : MvPolynomial (Fin n) ℂ) {D k : ℕ} (width : SupportWidth P D)
    {a b : ℝ} (ha : 0<a)
    (bounds : ∀ z : Fin n → ℂ, (∀ j, ‖z j‖=1) → ‖eval z P‖^2 ∈ Set.Icc a b)
    (r : Fin n → ℤ) (hr : HasNoShortRelation (k*D) r) :
    |univariateSpecLogMahler P r - logMahlerMeasure P| ≤
      ((b-a)/(b+a))^(k+1)/(1-(b-a)/(b+a)) := by
  let μ : Measure ℝ := volume.restrict (Set.Icc 0 1)
  let ν : Measure (Fin n → ℝ) := volume.restrict (Set.Icc 0 1)
  let _ : IsProbabilityMeasure μ := ⟨by simp [μ,Real.volume_Icc]⟩
  let _ : IsProbabilityMeasure ν := ⟨by simp [ν,Real.volume_Icc_pi]⟩
  let line (t : ℝ) (j : Fin n) := (r j:ℝ)*t
  have hl : Continuous line := by unfold line; fun_prop
  have bE (θ : Fin n → ℝ) : energy P θ ∈ Set.Icc a b :=
    bounds (torusPoint θ) (norm_torusPoint θ)
  let c := (a+b)/2
  have moments (j : ℕ) (hj : j<k) :
      (∫ t, (1-energy P (line t)/c)^(j+1) ∂μ) = ∫ θ, (1-energy P θ/c)^(j+1) ∂ν := by
    have band := ((centered_band P width c).pow (j+1)).mono (Nat.mul_le_mul_right D hj)
    have same := band.transfer r hr
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal, ← integral_complex_ofReal]
    simpa only [Pi.pow_apply,Complex.ofReal_pow] using same
  have diff := matched_moment_log_gap (μ := μ) (ν := ν) ha k
    ((energy_continuous P).comp hl).measurable (energy_continuous P).measurable
    (ae_of_all _ fun t => bE (line t)) (ae_of_all _ bE) moments
  simp only [Function.comp_apply,energy,Real.log_pow,Nat.cast_ofNat,integral_const_mul] at diff
  change |(∫ t, Real.log ‖eval (torusPoint (line t)) P‖ ∂μ) -
    ∫ θ, Real.log ‖eval (torusPoint θ) P‖ ∂ν| ≤ _
  rw [← mul_sub,abs_mul] at diff
  norm_num at diff
  linarith only [diff]

#print axioms MultivariableMahlerMeasure.Quantitative.original_log_gap

end MultivariableMahlerMeasure.Quantitative
