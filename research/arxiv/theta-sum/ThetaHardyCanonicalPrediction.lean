import ThetaHardyMellinPrimeEndpoint

/-! Mean square reconstruction of the original theta sum from its signed row powers. -/
noncomputable section
open Filter Topology
namespace Arxiv.«2501.03234».ThetaHardyCanonicalPrediction
open ThetaHardyEndpointIdentification ThetaHardyEndpointPaired ThetaCharacterPrimeMeans
open ThetaSignedHardyPower ThetaHardyPowerReflection ThetaDiagonalConstant
open ThetaNaturalPrimeMeans ThetaDyadicLaw

def prediction (d : ℝ) (p : ℕ) := Real.log p/2+diagonalConstant+moment p d-center d

lemma exact (p : ℕ) (d : ℝ) : (S p:ℝ)/p-prediction d p= -error d p := by
  unfold prediction error original ThetaCharacterPrimeMeans.residual
  ring

theorem reconstructed (hAP : ProgressionMangoldt) : ∃ C : ℝ, 0 < C ∧ ∀ (d : ℝ), 0 < d →
    (∃ V : ℝ, 0 ≤ V ∧ V ≤ C*d^2 ∧ Tendsto (primeMean (fun p => ((S p:ℝ)/p-prediction d p)^2)) atTop (𝓝 V)) ∧
      ∀ {q a : ℕ}, 0 < q → a < q → a.Coprime q →
        ∃ V : ℝ, 0 ≤ V ∧ V ≤ q.totient*(C*d^2) ∧
          Tendsto (progressionMean q a (fun p => ((S p:ℝ)/p-prediction d p)^2)) atTop (𝓝 V) := by
  simpa only [exact,neg_sq] using ThetaHardyMellinPrimeEndpoint.paired hAP

#print axioms exact
#print axioms reconstructed
end Arxiv.«2501.03234».ThetaHardyCanonicalPrediction
