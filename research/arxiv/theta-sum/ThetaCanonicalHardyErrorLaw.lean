import ThetaFiniteHardyPredictionLaw
import ThetaPositivePredictionRisk
import ThetaHardyCanonicalPrediction

/-! The same-prime canonical Hardy predictor has an atomless error with full support and positive limiting risk. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaCanonicalHardyErrorLaw
open ThetaDyadicLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans ThetaSignedHardyPower
open ThetaHardyPowerReflection ThetaDiagonalConstant ThetaFiniteHardyPredictionLaw
open ThetaSmoothPredictionErrors ThetaHardyCanonicalPrediction

def discrepancy (d : ℝ) (p : ℕ) := (S p:ℝ)/p-prediction d p

theorem original (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {d : ℝ} (hd : 0<d) : ∃ ν : ProbabilityMeasure ℝ,classLaw q r (discrepancy d) ν := by
  let J (z : Fin 1 → ℝ) := diagonalConstant+z 0-center d
  have hJ : LipschitzWith 1 J := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    change |(diagonalConstant+x 0-center d)-(diagonalConstant+y 0-center d)|≤(1:NNReal)*dist x y
    rw [show (diagonalConstant+x 0-center d)-(diagonalConstant+y 0-center d)=x 0-y 0 by ring]
    simpa [Real.dist_eq] using dist_le_pi_dist x y 0
  have H := ThetaFiniteHardyPredictionLaw.original hAP hq hr hu (D:=fun _ : Fin 1 => d) (fun _ => hd) hJ
  have e : (fun p : ℕ => (S p:ℝ)/p-Real.log p/2-J (samples (fun _ : Fin 1 => d) p))=discrepancy d := by
    funext p
    unfold discrepancy prediction J samples
    ring
  rwa [e] at H

theorem risk (hAP : ProgressionMangoldt) : ∃ C : ℝ,0<C ∧ ∀ d : ℝ,0<d →
    ∀ {q r : ℕ},0<q → r<q → r.Coprime q → ∃ v : ℝ,0<v ∧ v≤q.totient*(C*d^2) ∧
      Tendsto (progressionMean q r (fun p => discrepancy d p^2)) atTop (𝓝 v) := by
  obtain ⟨C,hC,H⟩ := reconstructed hAP
  refine ⟨C,hC,?_⟩
  intro d hd q r hq hr hu
  obtain ⟨ν,law⟩ := original hAP hq hr hu hd
  obtain ⟨v,_,bd,lim⟩ := (H d hd).2 hq hr hu
  exact ⟨v,ThetaPositivePredictionRisk.positive law lim,bd,lim⟩

#print axioms original
#print axioms risk
end Arxiv.«2501.03234».ThetaCanonicalHardyErrorLaw
