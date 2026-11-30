import ThetaFixedOrderResidueTables
import ThetaPairwiseFourierLoss

/-! Loss of the finite Fourier projection onto all modes visible to at most a fixed number of residue coordinates. -/
noncomputable section
open Finset Filter Topology Complex DirichletCharacter
open scoped ComplexConjugate
namespace Arxiv.«2501.03234».ThetaFixedOrderFourierLoss
open ThetaFixedOrderResidueTables (level periodic)
open ThetaFixedOrderConductorPacking (fits)
open ThetaPairwiseFourierLoss (Character model_risk)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaLevelCoefficients (centered value)
open ThetaVarianceExhaustion (transform)
open ThetaFiniteProjection (model)
open ThetaDisjointPrimeCofactors (missing)
local instance (h : ℕ) : NeZero (level h) := ⟨Nat.lcmUpto_ne_zero _⟩

def hidden (r h : ℕ) : Finset (Character h) := by classical exact univ.filter (fun χ => ¬fits r h χ.conductor)
def extra (r h : ℕ) := ∑ χ∈hidden r h,‖value χ‖^2
def floorRisk (r h : ℕ) := missing (level h)+extra r h
def coeff (r h : ℕ) (χ : Character h) : ℂ := by classical exact if fits r h χ.conductor then value χ else 0

theorem optimal_coeff (r h : ℕ) (hAP : ProgressionMangoldt) :
    Tendsto (primeMean (fun p => ‖(centered p:ℂ)-model (coeff r h) p‖^2)) atTop (𝓝 (floorRisk r h)) := by
  classical
  have s : (∑ χ : Character h,‖value χ-coeff r h χ‖^2)=extra r h := by
    unfold extra hidden
    rw [sum_filter]
    apply sum_congr rfl
    intro χ _
    by_cases hc : fits r h χ.conductor <;> simp [coeff,hc]
  simpa only [s,floorRisk] using model_risk h (coeff r h) hAP

theorem table_risk {r h : ℕ} {g : ℕ → ℕ → ℝ} (hg : periodic r h g) (hAP : ProgressionMangoldt) :
    ∃ L : ℝ,floorRisk r h≤L ∧ Tendsto (primeMean (fun p => (centered p-ThetaFixedOrderResidueTables.model r h g p)^2)) atTop (𝓝 L) := by
  classical
  let F := ThetaFixedOrderResidueTables.model r h g
  let b := transform (level h) F
  refine ⟨_,?_,ThetaHardyAdditivePeriods.replace (g:=fun p => ‖(centered p:ℂ)-model b p‖^2) ?_ (model_risk h b hAP)⟩
  · unfold floorRisk
    apply add_le_add_right
    have eq : extra r h=∑ χ∈hidden r h,‖value χ-b χ‖^2 := by
      apply sum_congr rfl
      intro χ mem
      have miss : ¬fits r h χ.conductor := (mem_filter.mp mem).2
      simp only [b,F,ThetaFixedOrderResidueTables.support hg χ miss,sub_zero]
    rw [eq]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => sq_nonneg _)
  · filter_upwards [eventually_gt_atTop (level h)] with p big pr
    have hc := pr.coprime_iff_not_dvd.mpr (fun dvd => big.not_ge (Nat.le_of_dvd (Nat.lcmUpto_pos _) dvd))
    simp only [b,F,ThetaVarianceExhaustion.inversion (ThetaFixedOrderResidueTables.on_mod hg) hc,←ofReal_sub,norm_real,Real.norm_eq_abs,sq_abs]

end Arxiv.«2501.03234».ThetaFixedOrderFourierLoss
#print axioms Arxiv.«2501.03234».ThetaFixedOrderFourierLoss.optimal_coeff
#print axioms Arxiv.«2501.03234».ThetaFixedOrderFourierLoss.table_risk
