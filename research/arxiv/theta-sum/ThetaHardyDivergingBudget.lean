import ThetaHardyClippedBudgetRisk
import ThetaHardyBudgetSchedule

/-! A deterministic sequence of separated original-row cutoffs fits any divergent budget and recovers the residual in prime mean square. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyDivergingBudget
open ThetaHardyBudgetCounts (height correction)
open ThetaHardyBudgetSelection (actual rows)
open ThetaHardyBudgetSchedule (step weight)
open ThetaHardyPrimeDensityFilter (ordinary)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaHardyHyperbolicEndpoint (cutoff)
open ThetaHardyEndpointDenominators (endpoint)

theorem schedule (hAP : ProgressionMangoldt) {B : ℕ → ℕ} (grow : Tendsto B ordinary atTop) :
    ∃ s : ℕ → ℕ,Tendsto s atTop atTop ∧ Tendsto (primeMean (fun p => (actual B (s p) p)^2)) atTop (𝓝 0) := by
  have lim := ((ThetaHardyHyperbolicEndpoint.limit.comp ThetaHardyBudgetCounts.grows).sub_const endpoint).norm.pow 2
  simp only [sub_self,norm_zero,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow] at lim
  have select (j : ℕ) : ∃ k : ℕ,j≤k ∧ ∀ᶠ X : ℕ in atTop,primeMean (fun p => (actual B k p)^2) X≤weight j := by
    have w : 0<weight j := by unfold weight;positivity
    obtain ⟨k,le,b⟩ := ((eventually_ge_atTop j).and (lim.eventually_lt_const w)).exists
    exact ⟨k,le,(ThetaHardyClippedBudgetRisk.original hAP grow k).eventually_le_const b⟩
  choose k large good using select
  choose N reached using (fun j => eventually_atTop.mp (good j))
  let s (p : ℕ) := k (step N p)
  have sg : Tendsto s atTop atTop := by
    apply tendsto_atTop.mpr
    intro J
    filter_upwards [(ThetaHardyBudgetSchedule.grows N).eventually_ge_atTop J] with p le
    exact le.trans (large _)
  exact ⟨s,sg,ThetaHardyBudgetSchedule.diagonal (fun j p => (actual B (k j) p)^2) (fun _ _ => sq_nonneg _) N reached⟩

end Arxiv.«2501.03234».ThetaHardyDivergingBudget
#print axioms Arxiv.«2501.03234».ThetaHardyDivergingBudget.schedule
