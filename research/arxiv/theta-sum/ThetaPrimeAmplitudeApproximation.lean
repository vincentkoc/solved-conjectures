import ThetaPrimeAmplitudeModel
import ThetaPrimeSquareMeanLimit

/-! Uniform quadratic-mean approximation of the canonical theta amplitude by fixed polynomials. -/
namespace Arxiv.«2501.03234».ThetaPrimeAmplitudeApproximation
open Finset Filter Real DirichletCharacter ThetaPrimitiveMomentLower ThetaPrimeAmplitudeModel
open ThetaConductorPolynomials ThetaConductorHarmonicTail ThetaDirichletEuler
noncomputable section

theorem original {ε : ℝ} (hε : 0<ε) : ∃ P : Poly,∀ᶠ p : ℕ in atTop,∀ [Fact p.Prime],
    2*(∑ χ∈good p,‖target χ-eval χ P‖^2) ≤ ε*p.totient := by
  obtain ⟨M,hM,hfixed⟩ := ((eventually_ge_atTop (1:ℕ)).and
    (ThetaPrimeSquareMeanLimit.fixed (show 0<ε/5184 by positivity))).exists
  have mpos : 0<(M:ℝ) := Nat.cast_pos.mpr hM
  let η := sqrt (ε/(324*(M:ℝ)^4))
  have ηpos : 0<η := sqrt_pos_of_pos (by positivity)
  have budget : 162*(M:ℝ)^4*η^2=ε/2 := by
    rw [show η^2=ε/(324*(M:ℝ)^4) from sq_sqrt (by positivity)]
    field_simp;ring
  obtain ⟨T,H⟩ := (ThetaUniformEulerCutoff.uniform ηpos).exists
  refine ⟨model M T,?_⟩
  filter_upwards [hfixed,eventually_ge_atTop T,eventually_gt_atTop (2:ℕ)] with p hF hT hp
  intro inst
  have row (χ : DirichletCharacter ℂ p) (_ : χ∈good p) :
      ‖target χ-eval χ (model M T)‖^2 ≤ 2592*‖LFunction χ 1^2-shortSum M χ^2‖^2+ε/2 := by
    apply (diff χ hT).trans
    apply add_le_add (le_refl _)
    rw [←budget]
    gcongr
    exact (H χ).le
  have U := sum_le_sum row
  simp only [sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul] at U
  have K := @hF inst
  have c := ThetaShortPrimeOrthogonality.count hp
  nlinarith only [U,K,congrArg (fun t : ℝ => t*(ε/2)) c]

#print axioms original
end
end Arxiv.«2501.03234».ThetaPrimeAmplitudeApproximation
