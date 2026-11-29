import ThetaFiniteHardyObservables
import ThetaContinuousPrimeObservables
import ThetaHardyAllDegreeLaws

/-! Joint weak convergence and exact support of a finite vector of signed moments and the original residual. -/
noncomputable section
open Set Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaJointHardyMomentLaw
open ThetaPrimeLaw ThetaProfiniteUnits ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
open ThetaFiniteHardyObservables ThetaContinuousPrimeObservables ThetaHardyPowerFunction
open ThetaHardyPowerPrimeLaw ThetaHardyAtomlessDegrees

abbrev Space (k : ℕ) := Data k × ℝ
def values {k : ℕ} (q : ℕ) (D : Fin k → ℝ) (p : ℕ) : Space k := (actual q D p,residual p)
def distribution {k : ℕ} (q : ℕ) {D : Fin k → ℝ} (hD : ∀ i,0<D i) (F : G →₁[haar] ℝ) :=
  law (model_cont q hD) F

theorem limit (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {k q : ℕ} (hq : 0<q) {D : Fin k → ℝ} (hD : ∀ i,0<D i) :
    Tendsto (ThetaLiftedPrimeMeasures.empirical (values q D)) atTop (𝓝 (distribution q hD F)) ∧
    (distribution q hD F : Measure (Space k)).support=range (model q D) ×ˢ univ :=
  ⟨ThetaContinuousPrimeObservables.limit hAP hF (model_cont q hD)
    (fun _ he => ThetaFiniteHardyObservables.close hq hD he),support hAP hF (model_cont q hD)⟩

lemma measure_set {F : G →₁[haar] ℝ} {k q : ℕ} {D : Fin k → ℝ} (hD : ∀ i,0<D i)
    {W : Set (Space k)} (hm : MeasurableSet W) :
    (distribution q hD F : Measure (Space k)) W=haar {x | (model q D x,F x)∈W} := by
  let T := ThetaContinuousPrimeObservables.image (model q D)
  have mt : Measurable T := (continuous_image (model_cont q hD)).measurable
  have mg : Measurable (fun x : G => (x,F x)) := measurable_id.prodMk (Lp.stronglyMeasurable F).measurable
  change (Measure.map T (Measure.map (fun x : G => (x,F x)) haar)) W=_
  rw [Measure.map_apply mt hm,Measure.map_apply mg (mt hm)]
  rfl

lemma null_moment {k q : ℕ} {D : Fin k → ℝ} (hD : ∀ i,0<D i) (i : Fin k) (F : G →₁[haar] ℝ)
    {B : Set ℝ} (hB : B.Countable) :
    (distribution q hD F : Measure (Space k)) ((fun z : Space k => z.1.2 i) ⁻¹' B)=0 := by
  have m : Measurable (fun z : Space k => z.1.2 i) :=
    ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).measurable
  rw [measure_set hD (m hB.measurableSet)]
  let : NullSingletonClass (haarLaw (markL1 (hD i)) : Measure ℝ) := atomless (hD i) (ThetaHardyAllDegreeHolder.outside (hD i))
  have v := hB.measure_zero (haarLaw (markL1 (hD i)) : Measure ℝ)
  rw [ThetaHardyPowerLawSymmetry.law_eq,Measure.map_apply (continuous_mark (hD i)).measurable hB.measurableSet] at v
  exact v

lemma null_residual (hAP : ProgressionMangoldt) {F : G →₁[haar] ℝ} (hF : Represents residual F)
    {k q : ℕ} {D : Fin k → ℝ} (hD : ∀ i,0<D i) {B : Set ℝ} (hB : B.Countable) :
    (distribution q hD F : Measure (Space k)) (Prod.snd ⁻¹' B)=0 := by
  rw [measure_set hD (measurable_snd hB.measurableSet)]
  let : NullSingletonClass (haarLaw F : Measure ℝ) := ThetaAtomlessHaarResidual.original hAP hF
  have v := hB.measure_zero (haarLaw F : Measure ℝ)
  change (Measure.map (fun x => F x) haar) B=0 at v
  rw [Measure.map_apply (Lp.stronglyMeasurable F).measurable hB.measurableSet] at v
  exact v

#print axioms limit
#print axioms null_moment
#print axioms null_residual
end Arxiv.«2501.03234».ThetaJointHardyMomentLaw
