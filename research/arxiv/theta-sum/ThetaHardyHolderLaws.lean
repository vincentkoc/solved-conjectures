import ThetaHardyHolderMass
import Mathlib.Probability.CDF

/-! Hölder bounds for the high-degree Hardy distribution functions in fixed prime progressions. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Real
namespace Arxiv.«2501.03234».ThetaHardyHolderLaws
open ThetaHardyFlipConcentration ThetaHardyGeometricMass ThetaHardyHolderMass
open ThetaProfiniteUnits ThetaHardyPowerFunction ThetaPrimeLaw ThetaHardyPowerPrimeLaw
open ThetaConditionalHaar ThetaShortConditionalLaw ThetaNaturalPrimeMeans

lemma mapped {d : ℝ} (hd : 0<d) (t r : ℝ) :
    (haarLaw (markL1 hd) : Measure ℝ).real (Metric.closedBall t r)=ThetaHardyFlipConcentration.mass d t r := by
  have rep : (fun x => markL1 hd x)=ᵐ[haar]mark d := (markIntegrable hd).coeFn_toL1
  change ((Measure.map (fun x => markL1 hd x) haar) _).toReal=_
  rw [Measure.map_congr rep,Measure.map_apply (continuous_mark hd).measurable Metric.isClosed_closedBall.measurableSet]
  rfl

theorem global {d : ℝ} (hd : 1 ≤ d) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (haarLaw (markL1 (show 0<d by linarith)) : Measure ℝ).real (Metric.closedBall t r)
      ≤ 2*(r/radius d 0)^exponent d := by
  rw [mapped]
  exact bound hd t hr

lemma restriction_le (F : G →₁[haar] ℝ) {q r : ℕ} (hAP : ProgressionMangoldt)
    (hq : 0<q) (hr : r<q) (hu : r.Coprime q) {E : Set ℝ} (mE : MeasurableSet E) :
    (law F (positive hAP hq hr hu) : Measure ℝ).real E ≤ q.totient*(haarLaw F : Measure ℝ).real E := by
  have m := (Lp.stronglyMeasurable F).measurable
  change ((Measure.map (fun x => F x) (cond haar (fibre q r))) E).toReal ≤
    q.totient*((Measure.map (fun x => F x) haar) E).toReal
  rw [Measure.map_apply m mE,Measure.map_apply m mE,cond_apply (ThetaConditionalHaar.measurable q r),
    ENNReal.toReal_mul,ENNReal.toReal_inv]
  have e : (haar (fibre q r)).toReal=1/(q.totient:ℝ) := ThetaConditionalHaar.mass hAP hq hr hu
  rw [e,one_div,inv_inv]
  exact mul_le_mul_of_nonneg_left (measureReal_mono inter_subset_right (measure_ne_top _ _)) (Nat.cast_nonneg _)

theorem progression (hAP : ProgressionMangoldt) {q a : ℕ} (hq : 0<q) (ha : a<q) (hu : a.Coprime q)
    {d : ℝ} (hd : 1 ≤ d) (t : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    (law (markL1 (show 0<d by linarith)) (positive hAP hq ha hu) : Measure ℝ).real (Metric.closedBall t r)
      ≤ q.totient*(2*(r/radius d 0)^exponent d) :=
  (restriction_le _ hAP hq ha hu Metric.isClosed_closedBall.measurableSet).trans
    (mul_le_mul_of_nonneg_left (global hd t hr) (Nat.cast_nonneg _))

lemma cdf_increment (μ : Measure ℝ) [IsProbabilityMeasure μ] {a b : ℝ} (h : a≤b) :
    cdf μ b-cdf μ a ≤ μ.real (Metric.closedBall a (b-a)) := by
  have c : μ.real (Ioc a b)=cdf μ b-cdf μ a := by
    change (μ (Ioc a b)).toReal=_
    rw [←measure_cdf μ,(cdf μ).measure_Ioc,ENNReal.toReal_ofReal (sub_nonneg.mpr ((cdf μ).mono h)),measure_cdf]
  rw [←c]
  apply measureReal_mono _ (measure_ne_top _ _)
  intro y hy
  change |y-a|≤b-a
  rw [abs_of_nonneg (sub_nonneg.mpr hy.1.le)]
  linarith only [hy.2]

theorem class_cdf (hAP : ProgressionMangoldt) {q a : ℕ} (hq : 0<q) (ha : a<q) (hu : a.Coprime q)
    {d : ℝ} (hd : 1 ≤ d) {s t : ℝ} (hst : s≤t) :
    let ν := law (markL1 (show 0<d by linarith)) (positive hAP hq ha hu)
    cdf (ν : Measure ℝ) t-cdf (ν : Measure ℝ) s ≤ q.totient*(2*((t-s)/radius d 0)^exponent d) :=
  (cdf_increment _ hst).trans (progression hAP hq ha hu hd s (sub_nonneg.mpr hst))

#print axioms global
#print axioms progression
#print axioms class_cdf
end Arxiv.«2501.03234».ThetaHardyHolderLaws
