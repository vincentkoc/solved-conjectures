import ThetaPairwiseResidueTables
import ThetaHardyConductorProjection
import ThetaConductorPredictionError

/-! Loss of the finite Fourier projection onto all modes visible to at least one pair of residue coordinates. -/
noncomputable section
open Finset Filter Topology Complex DirichletCharacter
open scoped ComplexConjugate
namespace Arxiv.«2501.03234».ThetaPairwiseFourierLoss
open ThetaPairwiseResidueTables (covers level periodic)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaLevelCoefficients (centered value)
open ThetaVarianceExhaustion (transform)
open ThetaFiniteProjection (model)
open ThetaDisjointPrimeCofactors (missing)
local instance (h : ℕ) : NeZero (level h) := ⟨Nat.lcmUpto_ne_zero _⟩

abbrev Character (h : ℕ) := DirichletCharacter ℂ (level h)
def hidden (h : ℕ) : Finset (Character h) := by classical exact univ.filter (fun χ => ¬covers h χ.conductor)
def extra (h : ℕ) := ∑ χ∈hidden h,‖value χ‖^2
def floorRisk (h : ℕ) := missing (level h)+extra h
def coeff (h : ℕ) (χ : Character h) : ℂ := by classical exact if covers h χ.conductor then value χ else 0

lemma model_risk (h : ℕ) (b : Character h → ℂ) (hAP : ProgressionMangoldt) :
    Tendsto (primeMean (fun p => ‖(centered p:ℂ)-model b p‖^2)) atTop
      (𝓝 (missing (level h)+∑ χ,‖value χ-b χ‖^2)) := by
  have v := ThetaHardyConductorProjection.variance hAP
  rw [ThetaConductorPredictionError.exact v hAP (level h)]
  exact ThetaFiniteProjection.squared_error b v hAP

theorem optimal_coeff (h : ℕ) (hAP : ProgressionMangoldt) :
    Tendsto (primeMean (fun p => ‖(centered p:ℂ)-model (coeff h) p‖^2)) atTop (𝓝 (floorRisk h)) := by
  classical
  have s : (∑ χ : Character h,‖value χ-coeff h χ‖^2)=extra h := by
    unfold extra hidden
    rw [sum_filter]
    apply sum_congr rfl
    intro χ _
    by_cases hc : covers h χ.conductor <;> simp [coeff,hc]
  simpa only [s,floorRisk] using model_risk h (coeff h) hAP

theorem table_risk {h : ℕ} {g : (ℕ × ℕ) → ℕ → ℝ} (hg : periodic h g) (hAP : ProgressionMangoldt) :
    ∃ L : ℝ,floorRisk h≤L ∧ Tendsto (primeMean (fun p => (centered p-ThetaPairwiseResidueTables.model h g p)^2)) atTop (𝓝 L) := by
  classical
  let F := ThetaPairwiseResidueTables.model h g
  let b := transform (level h) F
  refine ⟨_,?_,ThetaHardyAdditivePeriods.replace (g:=fun p => ‖(centered p:ℂ)-model b p‖^2) ?_ (model_risk h b hAP)⟩
  · unfold floorRisk
    apply add_le_add_right
    have eq : extra h=∑ χ∈hidden h,‖value χ-b χ‖^2 := by
      apply sum_congr rfl
      intro χ mem
      have miss : ¬covers h χ.conductor := (mem_filter.mp mem).2
      simp only [b,F,ThetaPairwiseResidueTables.support hg χ miss,sub_zero]
    rw [eq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (level h)] with p big pr
    have hc := pr.coprime_iff_not_dvd.mpr (fun dvd => big.not_ge (Nat.le_of_dvd (Nat.lcmUpto_pos _) dvd))
    simp only [b,F,ThetaVarianceExhaustion.inversion (ThetaPairwiseResidueTables.on_mod hg) hc,←ofReal_sub,norm_real,Real.norm_eq_abs,sq_abs]

end Arxiv.«2501.03234».ThetaPairwiseFourierLoss
#print axioms Arxiv.«2501.03234».ThetaPairwiseFourierLoss.optimal_coeff
#print axioms Arxiv.«2501.03234».ThetaPairwiseFourierLoss.table_risk
