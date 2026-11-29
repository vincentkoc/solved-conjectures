import ThetaSmoothPredictionErrors
import ThetaFiniteHardyObservables

/-! No Lipschitz forecast from finitely many same-prime Hardy moments carries an atom in its error law. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaFiniteHardyPredictionLaw
open ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
open ThetaPrimeUnitLifts ThetaSignedHardyPower ThetaHardyPowerFunction ThetaSmoothPrimePredictors
open ThetaSmoothPredictionErrors ThetaContinuousPredictorModels

def samples {k : ℕ} (D : Fin k → ℝ) (p : ℕ) := fun i => moment p (D i)

lemma continuous_vector {k : ℕ} {D : Fin k → ℝ} (hD : ∀ i,0<D i) : Continuous (vector D) :=
  continuous_pi (fun i => continuous_mark (hD i))

lemma approximates_vector {k : ℕ} {D : Fin k → ℝ} (hD : ∀ i,0<D i) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ p : ℕ in atTop,p.Prime → dist (samples D p) (vector D (point p))<ε := by
  have H := (eventually_all_finset (Finset.univ : Finset (Fin k))).mpr (fun i _ => approximates (hD i) he)
  filter_upwards [H] with p hp pr
  exact (dist_pi_lt_iff he).mpr fun i => by simpa [Real.dist_eq,samples,vector] using hp i (Finset.mem_univ _) pr

theorem original (hAP : ProgressionMangoldt) {q r : ℕ} (hq : 0<q) (hr : r<q) (hu : r.Coprime q)
    {k : ℕ} {D : Fin k → ℝ} (hD : ∀ i,0<D i) {J : (Fin k → ℝ) → ℝ} {L : NNReal} (hJ : LipschitzWith L J) :
    ∃ ν : ProbabilityMeasure ℝ,classLaw q r (fun p => (S p:ℝ)/p-Real.log p/2-J (samples D p)) ν := by
  apply ThetaSmoothPredictionErrors.ordinary hAP hq hr hu (g:=J ∘ vector D)
    (hJ.continuous.comp (continuous_vector hD)) _ (ThetaSmoothPrimePredictors.compose (finite hD) hJ)
  intro ε he
  have pos : 0<(L:ℝ)+1 := by positivity
  filter_upwards [approximates_vector hD (div_pos he pos)] with p hp pr
  have h := (lt_div_iff₀ pos).mp (hp pr)
  have b := hJ.dist_le_mul (samples D p) (vector D (point p))
  rw [Real.dist_eq] at b
  change |J (samples D p)-J (vector D (point p))|<ε
  nlinarith only [b,h,dist_nonneg (x:=samples D p) (y:=vector D (point p))]

#print axioms original
end Arxiv.«2501.03234».ThetaFiniteHardyPredictionLaw
