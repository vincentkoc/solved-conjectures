import ThetaHardyMaximalPrimeRecovery
import ThetaContinuousPrimeObservables

/-! The maximum normalized error of a finite family uses the same limiting Haar unit for every predictor. -/
noncomputable section
open Filter Topology MeasureTheory Real
namespace Arxiv.«2501.03234».ThetaHardyFamilyLaw
open ThetaHardyBinomialSamples ThetaHardyBinomialResidual ThetaHardyEndpointDenominators ThetaProfiniteUnits
open ThetaHardyEndpointIdentification ThetaHardyEndpointNumerators ThetaNaturalPrimeMeans ThetaCharacterPrimeMeans
open ThetaDiagonalConstant ThetaPrimeUnitLifts ThetaPrimeLaw ThetaContinuousPrimeObservables ThetaPrimeStatisticTransfer

variable {n : ℕ}
def predictors (K : Fin n → ℕ) (d : Fin n → ℝ) (x : G) (i : Fin n) := model (K i) (d i) x
def readings (K : Fin n → ℕ) (d : Fin n → ℝ) (p : ℕ) (i : Fin n) := actual (K i) (d i) p
def maximum (K : Fin n → ℕ) (d w : Fin n → ℝ) (p : ℕ) := ‖fun i => discrepancy (K i) (d i) p/w i‖
def profile (K : Fin n → ℕ) (d w : Fin n → ℝ) (x : G) := ‖fun i => (endpoint x-predictors K d x i)/w i‖
def observe (w : Fin n → ℝ) (z : (Fin n → ℝ)×ℝ) := ‖fun i => (z.2-diagonalConstant-z.1 i)/w i‖

lemma continuous_observe (w : Fin n → ℝ) : Continuous (observe w) := by
  unfold observe
  apply Continuous.norm
  apply continuous_pi
  intro i
  fun_prop

lemma measurable_profile (K : Fin n → ℕ) {d : Fin n → ℝ} (hd : ∀ i,0<d i) (w : Fin n → ℝ) :
    Measurable (profile K d w) :=
  (measurable_pi_lambda _ (fun i => ((Lp.stronglyMeasurable endpoint).measurable.sub
    (continuous_model (K i) (hd i)).measurable).div_const _)).norm

theorem weak (hAP : ProgressionMangoldt) (K : Fin n → ℕ) {d : Fin n → ℝ} (hd : ∀ i,0<d i) (w : Fin n → ℝ) :
    ∃ ν : ProbabilityMeasure ℝ,Tendsto (ThetaLiftedPrimeMeasures.empirical (maximum K d w)) atTop (𝓝 ν) ∧
      (ν : Measure ℝ)=haar.map (profile K d w) := by
  obtain ⟨F,rep,dec⟩ := ThetaHardyLatticeDecoder.represents (d:=1) (by norm_num)
  have eq := dec.trans (ThetaHardyLatticeDecoder.decodes (d:=1) (by norm_num))
  have cg : Continuous (predictors K d) := continuous_pi (fun i => continuous_model (K i) (hd i))
  have wc := continuous_observe w
  have H := ThetaContinuousPrimeObservables.limit hAP rep cg (f:=readings K d) (by
    intro ε he
    filter_upwards [(eventually_all_finset (Finset.univ : Finset (Fin n))).mpr (fun i _ => sampled (K i) (hd i) ε he)] with p hp prime
    exact (dist_pi_lt_iff he).mpr (fun i => by simpa only [readings,predictors,Real.dist_eq] using hp i (Finset.mem_univ _) prime))
  let ν := ProbabilityMeasure.map (law cg F) wc.measurable.aemeasurable
  refine ⟨ν,?_,?_⟩
  · apply ((ProbabilityMeasure.continuous_map wc).continuousAt.tendsto.comp H).congr'
    filter_upwards with X
    rw [Function.comp_apply,mapped _ wc.measurable]
    congr 1
    funext p
    apply congrArg (fun z : Fin n → ℝ => ‖z‖)
    funext i
    simp only [readings,discrepancy,ThetaCharacterPrimeMeans.residual]
    ring
  · change Measure.map (observe w) (Measure.map (ThetaContinuousPrimeObservables.image (predictors K d))
      (Measure.map (fun x : G => (x,F x)) haar))=_
    have mg : Measurable (fun x : G => (x,F x)) := measurable_id.prodMk (Lp.stronglyMeasurable F).measurable
    rw [Measure.map_map wc.measurable (continuous_image cg).measurable,
      Measure.map_map (wc.measurable.comp (continuous_image cg).measurable)
        mg]
    apply Measure.map_congr
    filter_upwards [eq] with x hx
    apply congrArg (fun z : Fin n → ℝ => ‖z‖)
    funext i
    change (F x-diagonalConstant-predictors K d x i)/w i=_
    rw [hx,add_sub_cancel_left]

#print axioms weak
end Arxiv.«2501.03234».ThetaHardyFamilyLaw
