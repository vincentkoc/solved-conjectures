import ThetaHardyBinomialSamples
import ThetaBoundedPredictorFourth

/-! The binomial row predictor and its error represent explicit Haar L² variables at the same prime. -/
noncomputable section
open Filter Topology MeasureTheory Finset
namespace Arxiv.«2501.03234».ThetaHardyBinomialResidual
open ThetaHardyBinomialCutoffs ThetaHardyBinomialSamples ThetaHardyBinomialWeights ThetaHardyPowerReflection
open ThetaHardyEndpointIdentification ThetaHardyEndpointRows ThetaHardyEndpointDenominators ThetaHardyEndpointPaired
open ThetaContinuousPredictorModels ThetaPrimeLaw ThetaProfiniteUnits ThetaCharacterPrimeMeans ThetaNaturalPrimeMeans
open ThetaHardyHyperbolicEndpoint ThetaSignedHardyPower ThetaDiagonalConstant

def discrepancy (k : ℕ) (d : ℝ) (p : ℕ) := (S p:ℝ)/p-
  (Real.log p/2+diagonalConstant+actual k d p)

lemma difference_eq (k : ℕ) (d : ℝ) (p : ℕ) : discrepancy k d p=original p-actual k d p := by
  unfold discrepancy original ThetaCharacterPrimeMeans.residual
  ring

theorem represents {d : ℝ} (hd : 0<d) (k : ℕ) :
    Represents (discrepancy k d) (asL1 (endpoint-predictor k hd)) := by
  obtain ⟨Y,hY,hy⟩ := ThetaContinuousPredictorModels.represents (continuous_model k hd) (sampled k hd)
  have a : ∀ᵐ x ∂haar,asL1 (endpoint-predictor k hd) x=asL1 endpoint x-Y x-0 := by
    filter_upwards [asL1_ae (endpoint-predictor k hd),asL1_ae endpoint,Lp.coeFn_sub endpoint (predictor k hd),
      predictor_ae k hd,hy] with x h₁ h₂ h₃ h₄ h₅
    simp only [h₁,h₂,h₃,Pi.sub_apply,h₄,h₅,sub_zero]
  rw [show discrepancy k d=(fun p => original p-actual k d p) from funext (difference_eq k d)]
  simpa only [sub_zero] using
    ThetaHardyEndpointPaired.subtract ThetaHardyEndpointIdentification.represents hY 0 a

lemma bounded {d : ℝ} (hd : 0<d) (k : ℕ) : ∃ B : ℝ,0≤B ∧ ∀ p : ℕ,p.Prime → |actual k d p|≤B := by
  choose M mnn mb using fun j => ThetaHardyEndpointFourth.bounded_moment (degree_pos hd j)
  let B (j : ℕ) := |coefficient k j| *(M j+|center (degree d j)|)
  have bnn (j : ℕ) : 0≤B j := mul_nonneg (abs_nonneg _) (add_nonneg (mnn j) (abs_nonneg _))
  refine ⟨∑ j∈range k,B j,sum_nonneg (fun j _ => bnn j),?_⟩
  intro p hp
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add (mb j p hp) le_rfl)) (abs_nonneg _)

theorem fourth (hAP : ProgressionMangoldt) {d : ℝ} (hd : 0<d) (k : ℕ) :
    ∃ D : ℝ,0<D ∧ ∀ᶠ X : ℕ in atTop,primeMean (fun p => discrepancy k d p^4) X≤D := by
  obtain ⟨B,bnn,b⟩ := bounded hd k
  apply ThetaBoundedPredictorFourth.original hAP (add_nonneg (abs_nonneg diagonalConstant) bnn)
  intro p hp
  rw [difference_eq,original]
  linarith only [abs_sub (residual p-diagonalConstant) (actual k d p),abs_sub (residual p) diagonalConstant,b p hp]

#print axioms represents
#print axioms fourth
end Arxiv.«2501.03234».ThetaHardyBinomialResidual
