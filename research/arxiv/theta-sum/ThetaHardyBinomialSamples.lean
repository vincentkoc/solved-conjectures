import ThetaHardyBinomialCutoffs
import ThetaFiniteHardyPredictionLaw

/-! The finite binomial predictor samples the actual prime rows and their corresponding Haar profiles. -/
noncomputable section
open Finset Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyBinomialSamples
open ThetaHardyBinomialCutoffs ThetaHardyBinomialWeights ThetaHardyEndpointWeights ThetaHardyPowerReflection
open ThetaHardyPowerFunction ThetaProfiniteUnits ThetaSignedHardyPower ThetaPrimeUnitLifts ThetaContinuousPredictorModels
open ThetaHardyEndpointIdentification ThetaHardyEndpointRows ThetaHardyEndpointDenominators ThetaPrimeLaw

def actual (k : ℕ) (d : ℝ) (p : ℕ) := ∑ j∈range k,coefficient k j*(moment p (degree d j)-center (degree d j))
def model (k : ℕ) (d : ℝ) (x : G) := ∑ j∈range k,coefficient k j*(mark (degree d j) x-center (degree d j))

lemma continuous_model (k : ℕ) {d : ℝ} (hd : 0<d) : Continuous (model k d) := by
  unfold model
  exact continuous_finsetSum _ (fun j _ => continuous_const.mul ((continuous_mark (degree_pos hd j)).sub continuous_const))

lemma sampled (k : ℕ) {d : ℝ} (hd : 0<d) : close (actual k d) (model k d) := by
  let L := ThetaPrimeAmplitudeLimit.primes
  have t (j : ℕ) : Tendsto (fun p : ℕ => moment p (degree d j)-mark (degree d j) (point p)) L (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε he
    change ∀ᶠ p : ℕ in ThetaPrimeAmplitudeLimit.primes,dist _ _ < ε
    rw [ThetaPrimeAmplitudeLimit.primes,eventually_inf_principal]
    simpa only [Real.dist_eq,sub_zero,Set.mem_ofPred_eq] using approximates (degree_pos hd j) he
  have all := tendsto_finsetSum (range k) (fun j _ => (t j).const_mul (coefficient k j))
  simp only [mul_zero,sum_const_zero] at all
  intro ε he
  have near := Metric.tendsto_nhds.mp all ε he
  change ∀ᶠ p : ℕ in ThetaPrimeAmplitudeLimit.primes,_ at near
  rw [ThetaPrimeAmplitudeLimit.primes,eventually_inf_principal] at near
  filter_upwards [near] with p h hp
  have b := h hp
  rw [Real.dist_eq,sub_zero] at b
  have eq : actual k d p-model k d (point p)=∑ j∈range k,coefficient k j*(moment p (degree d j)-mark (degree d j) (point p)) := by
    rw [actual,model,←sum_sub_distrib];apply sum_congr rfl;intro j _;ring
  simpa only [eq] using b

lemma predictor_ae (k : ℕ) {d : ℝ} (hd : 0<d) :
    (fun x => predictor k hd x)=ᵐ[haar]model k d := by
  let A (j : ℕ) := coefficient k j • markL2 (degree_pos hd j)
  filter_upwards [Lp.coeFn_fun_finsetSum (range k) A,
    (eventually_all_finset (range k)).mpr (fun j _ => (Lp.coeFn_smul (coefficient k j) (markL2 (degree_pos hd j))).and
      (coe_mark (degree_pos hd j)))] with x hx h
  change (∑ j∈range k,A j) x=_ at hx ⊢
  rw [hx]
  apply sum_congr rfl
  intro j hj
  have a := (h j hj).1
  change A j x=coefficient k j*markL2 (degree_pos hd j) x at a
  rw [a,(h j hj).2]
  rfl

#print axioms sampled
#print axioms predictor_ae
end Arxiv.«2501.03234».ThetaHardyBinomialSamples
