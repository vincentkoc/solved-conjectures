import ThetaHardySparseSeparation
import ThetaPrimitiveHyperbolaAsymptotic

/-! The number of original Hardy rows selected by the double-logarithmic cutoff. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardySparseRowCount
open ThetaHardyDoubleLogCutoff (height)
open ThetaHardyExtremeCutoff (extreme labels)
open ThetaPrimitiveHardyInjection (injective_of_small)

theorem original : Tendsto (fun p : ℕ => ((extreme p (height p)).card:ℝ)/
    ((height p:ℝ)*(1+log (height p:ℝ)))) (atTop ⊓ principal {p : ℕ | p.Prime}) (𝓝 (2/π^2)) := by
  apply Tendsto.congr' _ ((ThetaPrimitiveHyperbolaAsymptotic.normalized.comp ThetaHardyDoubleLogCutoff.grows).mono_left inf_le_left)
  unfold Filter.EventuallyEq
  rw [eventually_inf_principal]
  filter_upwards [ThetaHardySparseSeparation.admissible,eventually_gt_atTop 2] with p ⟨ok,lt,size⟩ big hp
  change p.Prime at hp
  let : Fact p.Prime := ⟨hp⟩
  rw [ThetaHardyExtremeCutoff.exact_set (hp.eq_two_or_odd.resolve_left (by omega)) ok,card_image_of_injOn (injective_of_small lt size)]
  rfl

end Arxiv.«2501.03234».ThetaHardySparseRowCount
#print axioms Arxiv.«2501.03234».ThetaHardySparseRowCount.original
