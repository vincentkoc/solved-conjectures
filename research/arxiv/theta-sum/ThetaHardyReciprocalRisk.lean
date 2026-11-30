import ThetaHardyFixedBudgetRisk

/-! The reciprocal hyperbola has the same original prime mean-square error as its separated signed-row subtotal. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyReciprocalRisk
open ThetaHardyLabelMoment (weighted)
open ThetaHardyEndpointDenominators (endpoint)
open ThetaHardyHyperbolicEndpoint (cutoff)
open ThetaHardyEndpointIdentification (original asL1 asL1_ae sections_ae)
open ThetaPrimeLaw (Represents)
open ThetaNaturalPrimeMeans (primeMean ProgressionMangoldt)
open ThetaProfiniteUnits (haar)
open ThetaDiagonalConstant (diagonalConstant)
open ThetaCharacterPrimeMeans (residual)

lemma periodic_lift (h : ℕ) : Represents (weighted h h) (asL1 (cutoff h)) := by
  intro ε he
  refine ⟨h,weighted h h,ThetaHardyFixedBudgetModel.periodic h,?_,?_⟩
  · filter_upwards with X
    simpa only [sub_self,abs_zero,primeMean,sum_const_zero,zero_div] using he.le
  · have z : (fun x => |asL1 (cutoff h) x-ThetaProfiniteUnits.cylinder h (weighted h h) x|)=ᵐ[haar] (fun _ => (0:ℝ)) := by
      filter_upwards [asL1_ae (cutoff h),sections_ae h (fun b => h/b) (fun _ => 1)] with x a b
      change cutoff h x=ThetaProfiniteUnits.cylinder h (weighted h h) x at b
      rw [a,b,sub_self,abs_zero]
    rw [integral_congr_ae z,integral_zero]
    exact he.le

lemma represented (h : ℕ) : Represents (fun p => original p-weighted h h p) (asL1 (endpoint-cutoff h)) := by
  have sub := ThetaHardyEndpointPaired.subtract ThetaHardyEndpointIdentification.represents (periodic_lift h) 0 (D:=asL1 (endpoint-cutoff h))
  simp only [sub_zero] at sub
  apply sub
  filter_upwards [asL1_ae _,Lp.coeFn_sub endpoint (cutoff h),asL1_ae endpoint,asL1_ae (cutoff h)] with x a b c d
  rw [a,b,c,d]
  rfl

theorem original_risk (hAP : ProgressionMangoldt) (h : ℕ) :
    Tendsto (primeMean (fun p => (original p-weighted h h p)^2)) atTop (𝓝 (‖cutoff h-endpoint‖^2)) := by
  let M := ∑ i∈range h.factorial,|weighted h h i|
  have pos : 0≤M := sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨_,_,fourth⟩ := ThetaHardyFixedBudgetRisk.fourth hAP (L:=|diagonalConstant|+M) (by positivity)
    (f:=fun p => original p-weighted h h p) (fun p _ => by
      have bound : |weighted h h (p%h.factorial)|≤M := single_le_sum (f:=fun i => |weighted h h i|)
        (fun _ _ => abs_nonneg _) (mem_range.mpr (Nat.mod_lt _ (Nat.factorial_pos _)))
      rw [ThetaHardyFixedBudgetModel.periodic h p] at bound
      unfold original
      linarith only [abs_sub (residual p-diagonalConstant) (weighted h h p),abs_sub (residual p) diagonalConstant,bound])
  rw [norm_sub_rev]
  exact ThetaHardyEndpointPrimeSquares.test hAP (represented h) fourth

end Arxiv.«2501.03234».ThetaHardyReciprocalRisk
#print axioms Arxiv.«2501.03234».ThetaHardyReciprocalRisk.original_risk
