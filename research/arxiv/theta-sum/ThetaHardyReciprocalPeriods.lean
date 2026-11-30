import ThetaHardyLabelMoment
import ThetaHardyAdditivePeriods

/-! A product-cutoff reciprocal hyperbola is a sum of separate periodic rows with individual periods at most the cutoff. -/
noncomputable section
open Finset Filter Topology Real
namespace Arxiv.«2501.03234».ThetaHardyReciprocalPeriods
open ThetaHardyLabelMoment (weighted)
open ThetaPeriodMeans (OnMod)
open ThetaRowCorrelations (row low)
open ThetaHardyAdditivePeriods (bank periodic)

def terms (h d p : ℕ) : ℝ := if d≠1 then 1/(d:ℝ)*row d (h/d) p else 0

theorem period (h : ℕ) : periodic h (terms h) := by
  intro d _ n
  unfold terms
  rw [ThetaRowCorrelations.row_onMod d (h/d) n]

theorem total (h p : ℕ) : bank h (terms h) p=weighted h h p := by
  have eq : ((Icc 1 h).filter fun d => d≠1)=Icc 2 h := by
    ext d;simp only [mem_filter,mem_Icc];omega
  unfold bank terms weighted low
  rw [←sum_filter,eq]

end Arxiv.«2501.03234».ThetaHardyReciprocalPeriods
#print axioms Arxiv.«2501.03234».ThetaHardyReciprocalPeriods.total
