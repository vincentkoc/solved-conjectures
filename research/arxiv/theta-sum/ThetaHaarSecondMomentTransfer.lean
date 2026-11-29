import ThetaHaarCylinderDifference
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Lower semicontinuous transfer of nonnegative continuous costs from primes to the Haar representative. -/
namespace Arxiv.«2501.03234».ThetaHaarSecondMomentTransfer
open Finset Filter Topology MeasureTheory ThetaProfiniteUnits ThetaPrimeLaw ThetaNaturalPrimeMeans
open ThetaCharacterPrimeMeans
noncomputable section

private theorem finite_integral {α : Type*} [Fintype α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsFiniteMeasure μ] (f : α → ℝ) : Integrable f μ := by
  apply (integrable_const (∑ i,‖f i‖)).mono' (measurable_of_countable f).aestronglyMeasurable
  exact Eventually.of_forall (fun i => single_le_sum (f:=fun j => ‖f j‖) (fun _ _ => norm_nonneg _) (mem_univ i))

theorem cost (hAP : ProgressionMangoldt) {f : ℕ → ℝ} {F : G →₁[haar] ℝ} (hF : Represents f F)
    {φ : ℝ → ℝ} (hφ : Continuous φ) (pos : ∀ x, 0 ≤ φ x) {L : ℝ} (hL : 0 ≤ L)
    (h : Tendsto (primeMean (fun n => φ (f n))) atTop (𝓝 L)) :
    Integrable (fun w => φ (F w)) haar ∧ (∫ w,φ (F w) ∂haar) ≤ L := by
  let μ := (haarLaw F : Measure ℝ)
  have H := lintegral_le_liminf_lintegral_of_forall_isOpen_measure_le_liminf_measure
    (μ:=μ) (μs:=fun n => (empirical f n : Measure ℝ)) hφ pos
    (fun s hs => ProbabilityMeasure.le_liminf_measure_open_of_tendsto (empirical_tendsto hAP hF) hs)
  have eq (n : ℕ) (hn : 2 ≤ n) :
      (∫⁻ x,ENNReal.ofReal (φ x) ∂(empirical f n))=ENNReal.ofReal (primeMean (fun j => φ (f j)) n) := by
    have I : Integrable φ (empirical f n : Measure ℝ) := by
      rw [empirical,ProbabilityMeasure.toMeasure_map,integrable_map_measure hφ.aestronglyMeasurable (measurable_of_countable _).aemeasurable]
      exact finite_integral _ _
    rw [←ofReal_integral_eq_lintegral_ofReal I (Eventually.of_forall pos),empirical_integral hn f hφ.measurable]
  have T := (ENNReal.continuous_ofReal.continuousAt.tendsto.comp h).congr' ((eventually_ge_atTop 2).mono (fun n hn => (eq n hn).symm))
  have V : (∫⁻ x,ENNReal.ofReal (φ x) ∂μ) ≤ ENNReal.ofReal L := H.trans_eq T.liminf_eq
  have hi : Integrable φ μ := ⟨hφ.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal (Eventually.of_forall pos)).mpr (V.trans_lt ENNReal.ofReal_lt_top)⟩
  have hf := (Lp.aestronglyMeasurable F).aemeasurable
  have hr : Integrable (fun w => φ (F w)) haar := (integrable_map_measure hφ.aestronglyMeasurable hf).mp hi
  refine ⟨hr,?_⟩
  rw [←haarLaw_integral F hφ]
  rw [←ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall pos)] at V
  exact (ENNReal.ofReal_le_ofReal_iff hL).mp V

#print axioms cost
end
end Arxiv.«2501.03234».ThetaHaarSecondMomentTransfer
