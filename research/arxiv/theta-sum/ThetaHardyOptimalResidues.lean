import ThetaHardyAdditiveRisk

/-! The primitive conductor tail is the attained least limiting risk among real additive residue predictors. -/
noncomputable section
open Finset Filter Topology Complex
namespace Arxiv.«2501.03234».ThetaHardyOptimalResidues
open ThetaHardyConductorProjection (omitted)
open ThetaHardyAdditivePeriods (bank periodic)
open ThetaHardyAdditiveRisk (component best penalty)
open ThetaFiniteProjection (model)
open ThetaLevelCoefficients (centered)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
local instance (h : ℕ) : NeZero h.factorial := ⟨(Nat.factorial_pos _).ne'⟩

def errors (h : ℕ) : Set ℝ := {v | ∃ g, periodic h g ∧
  Tendsto (primeMean (fun p => (centered p-bank h g p)^2)) atTop (𝓝 v)}

lemma dominates {h : ℕ} {g : ℕ → ℕ → ℝ} : omitted h≤omitted h+penalty h g :=
  le_add_of_nonneg_right (sum_nonneg (fun _ _ => sq_nonneg _))

theorem attained (h : ℕ) (hAP : ProgressionMangoldt) :
    Tendsto (primeMean (fun p => (centered p-bank h (component h) p)^2)) atTop (𝓝 (omitted h)) := by
  have lim := ThetaHardyAdditiveRisk.exact_risk (ThetaHardyAdditiveRisk.component_period h) hAP
  have alt : Tendsto (primeMean (fun p => (centered p-(model (best h) p).re)^2)) atTop
      (𝓝 (omitted h+penalty h (component h))) := by
    refine ThetaHardyAdditivePeriods.replace ?_ lim
    filter_upwards [eventually_gt_atTop h.factorial] with p large pr
    rw [ThetaHardyAdditiveRisk.real_model (pr.coprime_iff_not_dvd.mpr (fun dv => large.not_ge (Nat.le_of_dvd (Nat.factorial_pos h) dv)))]
  have le := le_of_tendsto_of_tendsto' alt (ThetaHardyAdditiveRisk.best_risk h hAP) (fun X => by
    unfold primeMean
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_le_sum
    intro p _
    have re := abs_re_le_norm ((centered p:ℂ)-model (best h) p)
    simp only [sub_re,ofReal_re] at re
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) re 2)
  rwa [le_antisymm le dominates] at lim

theorem least (h : ℕ) (hAP : ProgressionMangoldt) : IsLeast (errors h) (omitted h) := by
  refine ⟨⟨component h,ThetaHardyAdditiveRisk.component_period h,attained h hAP⟩,?_⟩
  rintro _ ⟨g,hg,lim⟩
  rw [tendsto_nhds_unique lim (ThetaHardyAdditiveRisk.exact_risk hg hAP)]
  exact dominates

end Arxiv.«2501.03234».ThetaHardyOptimalResidues
#print axioms Arxiv.«2501.03234».ThetaHardyOptimalResidues.attained
#print axioms Arxiv.«2501.03234».ThetaHardyOptimalResidues.least
