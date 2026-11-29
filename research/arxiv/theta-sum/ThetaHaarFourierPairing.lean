import ThetaHaarWeightedTransfer
import ThetaFiniteProjection

/-! Identification of every finite real Fourier pairing of the canonical prime residual with its Haar pairing. -/
namespace Arxiv.«2501.03234».ThetaHaarFourierPairing
open Finset Filter Topology MeasureTheory Complex ThetaProfiniteUnits ThetaPrimeLaw ThetaCharacterPrimeMeans
open ThetaLevelCoefficients ThetaDirichletRows ThetaNaturalPrimeMeans ThetaDiagonalConstant
open ThetaFiniteProjection ThetaPeriodMeans
open scoped ComplexConjugate
noncomputable section

def test {q : ℕ} [NeZero q] (b : DirichletCharacter ℂ q → ℂ) (n : ℕ) := (model b n).re

theorem periodic {q : ℕ} [NeZero q] (b : DirichletCharacter ℂ q → ℂ) : OnMod q (test b) := by
  intro n;simp [test,model,symbol,ZMod.natCast_mod]

theorem covariance (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {q : ℕ} [NeZero q] (b : DirichletCharacter ℂ q → ℂ) :
    (∫ x,cylinder q (test b) x*(F x-diagonalConstant) ∂haar)=∑ χ,(value χ*conj (b χ)).re := by
  obtain ⟨Y,hY,E⟩ := ThetaHaarCylinderDifference.represents hF 1 (g:=fun _ => diagonalConstant) (fun _ => rfl)
  have H := ThetaHaarWeightedTransfer.weighted hAP hY (NeZero.pos q) (periodic b)
  have J := pairing (fun n => (centered n:ℂ)) value b (fun χ => by
    simpa only [mul_comm (centered _:ℂ)] using coefficient_limit χ hAP)
  have K := continuous_re.continuousAt.tendsto.comp J
  simp only [Function.comp_def,meanC_re,re_sum] at K
  have T : Tendsto (ThetaNaturalPrimeMeans.primeMean (fun n => test b n*centered n)) atTop
      (𝓝 (∑ χ,(value χ*conj (b χ)).re)) := by
    simpa only [test,mul_re,ofReal_re,conj_re,ofReal_im,zero_mul,sub_zero,mul_comm (centered _)] using K
  have e := tendsto_nhds_unique H T
  rw [←e]
  exact integral_congr_ae (E.mono fun x hx => congrArg (fun t : ℝ => cylinder q (test b) x*t) hx.symm)

#print axioms covariance
end
end Arxiv.«2501.03234».ThetaHaarFourierPairing
