import ThetaHardyProfileContinuation
import Mathlib.Analysis.Meromorphic.Order

/-! The pole has order one and residue one half. Subtracting the odd zeta factor recovers the endpoint. -/
noncomputable section
open Filter Topology Set Complex MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyProfilePole
open ThetaProfiniteUnits ThetaHardyProfileMajorants ThetaHardyProfileContinuation ThetaHardyEndpointPowerSaving
open ThetaHardyHolomorphicRemainder ThetaHardyDiagonalContinuation ThetaHardyEndpointDenominators
open DirichletCharacter

def numerator (x : G) (s : ℂ) := (s-1)*regularPart x s+LFunctionTrivChar₁ 2 s
lemma one_mem : (1:ℂ)∈region := by
  change 1-saving<(1:ℂ).re
  simpa using saving_pos

lemma numerator_analytic {x : G} (hx : regular x) : AnalyticAt ℂ (numerator x) 1 := by
  have h : AnalyticAt ℂ (fun s : ℂ => s-1) 1 := analyticAt_id.sub analyticAt_const
  exact (h.mul (analytic_part hx 1 one_mem)).add ((differentiable_LFunctionTrivChar₁ 2).analyticAt 1)

lemma numerator_one (x : G) : numerator x 1=1/2 := by
  norm_num [numerator,LFunctionTrivChar₁,Function.update_self]

lemma quotient (x : G) {s : ℂ} (hs : s≠1) : extended x s=numerator x s/(s-1) := by
  rw [numerator,LFunctionTrivChar₁,Function.update_of_ne hs,extended]
  field_simp [sub_ne_zero.mpr hs,ThetaHardyDiagonalContinuation.diagonal]

theorem meromorphic {x : G} (hx : regular x) : MeromorphicOn (extended x) region := by
  intro s hs
  by_cases h : s=1
  · subst s
    have g : AnalyticAt ℂ (fun s : ℂ => s-1) 1 := analyticAt_id.sub analyticAt_const
    apply (((numerator_analytic hx).meromorphicAt).div g.meromorphicAt).congr
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (quotient x hs).symm
  · exact (analytic_off hx s ⟨hs,h⟩).meromorphicAt

theorem order_one {x : G} (hx : regular x) : meromorphicOrderAt (extended x) 1=(-1:ℤ) := by
  apply (meromorphicOrderAt_eq_int_iff (meromorphic hx 1 one_mem)).mpr
  refine ⟨numerator x,numerator_analytic hx,by rw [numerator_one];norm_num,?_⟩
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [quotient x hs]
  simp [div_eq_mul_inv,mul_comm]

theorem residue_half {x : G} (hx : regular x) :
    Tendsto (fun s : ℂ => (s-1)*extended x s) (𝓝[≠] 1) (𝓝 (1/2)) := by
  rw [← numerator_one x]
  apply ((numerator_analytic hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [quotient x hs]
  field_simp [sub_ne_zero.mpr hs]

theorem boundary {x : G} (hx : regular x)
    (h : EqOn (extended x) (ThetaHardyDirichletProfile.profile x) right) :
    Tendsto (fun s : ℂ => ThetaHardyDirichletProfile.profile x s-diagonal s)
      (𝓝[right] 1) (𝓝 (endpoint x:ℂ)) := by
  have atOne : regularPart x 1=(endpoint x:ℂ) := by simp [regularPart,at_zero]
  rw [← atOne]
  apply ((analytic_part hx 1 one_mem).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [← h hs,extended,add_sub_cancel_right]

#print axioms meromorphic
#print axioms order_one
#print axioms residue_half
#print axioms boundary
end Arxiv.«2501.03234».ThetaHardyProfilePole
