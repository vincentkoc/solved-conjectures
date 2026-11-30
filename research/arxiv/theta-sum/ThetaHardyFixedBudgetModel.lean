import ThetaHardySignedTailApproximation
import ThetaHardyEndpointPaired
import ThetaHardySignedTailMesh

/-! A fixed separated subtotal of the original even rows represents its reciprocal hyperbola in Haar space. -/
noncomputable section
open Finset Filter Topology Real MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyFixedBudgetModel
open ThetaHardyExtremeCutoff (extreme labels)
open ThetaHardySignedTailApproximation (signedRows)
open ThetaHardySignedTailMesh (axisWeight)
open ThetaHardyLabelMoment (weighted)
open ThetaHardyHyperbolicEndpoint (cutoff)
open ThetaHardyEndpointIdentification (original asL1 asL1_ae sections_ae)
open ThetaNaturalPrimeMeans (primeMean prime_mean_of_convergence)
open ThetaPrimeLaw (Represents)
open ThetaPeriodMeans (OnMod)
open ThetaProfiniteUnits (haar)
open ThetaHardyEndpointDenominators (endpoint)

def centered (h p : ℕ) := signedRows p (extreme p h)/(p:ℝ)-axisWeight h
def error (h p : ℕ) := original p-centered h p

lemma periodic (h : ℕ) : OnMod h.factorial (weighted h h) :=
  ThetaConditionalRows.low_onMod (fun d m _ => Nat.dvd_factorial (by have := (mem_Icc.mp m).1;omega)
    (mem_Icc.mp m).2) _ _

lemma fit {h : ℕ} (pos : 0<h) : ∀ᶠ p : ℕ in atTop,ThetaHardyExtremeCutoff.eligible p h ∧ h<p ∧ 2*h^2<p :=
  (ThetaHardyExtremeCutoff.eventually_eligible pos).and ((eventually_gt_atTop h).and (eventually_gt_atTop _))

lemma close {h : ℕ} (pos : 0<h) {ε : ℝ} (e : 0<ε) :
    ∀ᶠ p : ℕ in atTop,p.Prime → |centered h p-weighted h h p|<ε := by
  have L := (tendsto_const_nhds (x:=(6:ℝ)*h^2)).div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [fit pos,L.eventually_lt_const e,eventually_gt_atTop 2] with p ⟨ok,lt,cap⟩ q big pr
  let : Fact p.Prime := ⟨pr⟩
  have odd := pr.eq_two_or_odd.resolve_left (show p≠2 by omega)
  have u := ThetaHardySignedTailApproximation.original odd lt cap
  have posp : (0:ℝ)<p := Nat.cast_pos.mpr (by omega)
  unfold centered
  rw [ThetaHardyExtremeCutoff.exact_set odd ok,←ThetaHardyRowPrediction.predicted_prime]
  have eq : ThetaHardyFullCharge.massCharge p h=axisWeight h+weighted h h p :=
    ThetaHardyFullCharge.mass_eq p h
  rw [show signedRows p (ThetaHardyRowPrediction.predicted p h)/(p:ℝ)-axisWeight h-weighted h h p=
      (signedRows p (ThetaHardyRowPrediction.predicted p h)-(p:ℝ)*ThetaHardyFullCharge.massCharge p h)/p by
        rw [eq];field_simp;ring,abs_div,abs_of_pos posp]
  exact (div_le_div_of_nonneg_right u posp.le).trans_lt q

theorem represents {h : ℕ} (pos : 0<h) : Represents (centered h) (asL1 (cutoff h)) := by
  have mean : Tendsto (primeMean (fun p => |centered h p-weighted h h p|)) atTop (𝓝 0) := by
    apply prime_mean_of_convergence
    intro ε he
    simpa only [sub_zero,abs_abs] using close pos he
  intro ε he
  refine ⟨h,weighted h h,periodic h,mean.eventually_le_const he,?_⟩
  have eq : (fun x => |asL1 (cutoff h) x-ThetaProfiniteUnits.cylinder h (weighted h h) x|)=ᵐ[haar] (fun _ => (0:ℝ)) := by
    filter_upwards [asL1_ae (cutoff h),sections_ae h (fun b => h/b) (fun _ => 1)] with x a b
    change cutoff h x=ThetaProfiniteUnits.cylinder h (weighted h h) x at b
    rw [a,b,sub_self,abs_zero]
  rw [integral_congr_ae eq,integral_zero]
  exact he.le

theorem difference {h : ℕ} (pos : 0<h) : Represents (error h) (asL1 (endpoint-cutoff h)) := by
  have sub := ThetaHardyEndpointPaired.subtract ThetaHardyEndpointIdentification.represents (represents pos) 0 (D:=asL1 (endpoint-cutoff h))
  simp only [sub_zero] at sub
  apply sub
  filter_upwards [asL1_ae _,Lp.coeFn_sub endpoint (cutoff h),asL1_ae endpoint,asL1_ae (cutoff h)] with x a b c d
  rw [a,b,c,d]
  rfl

end Arxiv.«2501.03234».ThetaHardyFixedBudgetModel
#print axioms Arxiv.«2501.03234».ThetaHardyFixedBudgetModel.represents
#print axioms Arxiv.«2501.03234».ThetaHardyFixedBudgetModel.difference
