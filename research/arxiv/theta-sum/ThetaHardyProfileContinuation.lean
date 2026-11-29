import ThetaHardyDiagonalContinuation
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.Convex

/-! Simultaneous agreement with the signed Hardy Dirichlet series throughout its initial half-plane. -/
noncomputable section
open Filter Topology Set Complex MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyProfileContinuation
open ThetaProfiniteUnits ThetaHardyEndpointPowerSaving ThetaHardyProfileMajorants
open ThetaHardyHolomorphicRemainder ThetaHardyDiagonalContinuation ThetaHardyEndpointDenominators
open ThetaHardyPowerReflection ThetaHardyPowerFunction

def region := {s : ℂ | 1-saving < s.re}
def right := {s : ℂ | 1<s.re}
def regularPart (x : G) (s : ℂ) := continuation x (s-1)
def extended (x : G) (s : ℂ) := regularPart x s+diagonal s

lemma within {s : ℂ} (hs : s∈right) : s∈region := by
  change 1<s.re at hs
  change 1-saving<s.re
  linarith [saving_pos]

theorem analytic_part {x : G} (hx : regular x) : AnalyticOnNhd ℂ (regularPart x) region := by
  intro s hs
  have h : s-1∈domain := by
    change 1-saving<s.re at hs
    change -saving<(s-1).re
    simp only [sub_re,one_re];linarith
  have hshift : AnalyticAt ℂ (fun w : ℂ => w-1) s := analyticAt_id.sub analyticAt_const
  exact AnalyticAt.comp (f:=fun w : ℂ => w-1) (ThetaHardyHolomorphicRemainder.analytic hx _ h) hshift

theorem analytic_off {x : G} (hx : regular x) : AnalyticOnNhd ℂ (extended x) (region \ {1}) := by
  let U : Set ℂ := {s | s≠1}
  have ho : IsOpen U := isClosed_singleton.isOpen_compl
  have hol : AnalyticOnNhd ℂ diagonal U := DifferentiableOn.analyticOnNhd
    (fun s hs => (DirichletCharacter.differentiableAt_LFunction (1:DirichletCharacter ℂ 2) s (.inl hs)).differentiableWithinAt) ho
  intro s hs
  exact (analytic_part hx s hs.1).add (hol s hs.2)

def excess (n : ℕ) : ℝ := 1+1/((n:ℝ)+1)
def sample (n : ℕ) : ℂ := 1+(excess n:ℂ)
lemma excess_pos (n : ℕ) : 0<excess n := by unfold excess;positivity
lemma accumulates : Tendsto sample atTop (𝓝 2) := by
  have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)
  have t := (Complex.continuous_ofReal.tendsto _).comp ((tendsto_const_nhds (x:=(1:ℝ))).add h)
  convert ((tendsto_const_nhds (x:=(1:ℂ))).add t) using 1 <;> first | rfl | norm_num [sample,excess,Function.comp_def]

lemma sample_ne (n : ℕ) : sample n≠2 := by
  intro h
  have H := congrArg Complex.re h
  simp only [sample,Complex.add_re,Complex.one_re,Complex.ofReal_re,Complex.re_ofNat] at H
  unfold excess at H
  have : 0<1/((n:ℝ)+1) := by positivity
  linarith

lemma sample_eq {x : G} {d : ℝ} (hd : 0<d)
    (h : continuation x (d:ℂ)=(ThetaHardyEndpointWeights.centered d x:ℝ)) :
    extended x (1+(d:ℂ))=ThetaHardyDirichletProfile.profile x (1+(d:ℂ)) := by
  have t := (ThetaHardyDirichletProfile.bridge x (show 1<1+d by linarith)).LSeries_eq
  rw [show (1:ℝ)+d-1=d by ring] at t
  push_cast at t
  rw [extended,regularPart,add_sub_cancel_left,h,positive_degree hd]
  unfold ThetaHardyEndpointWeights.centered
  simp [ThetaHardyDirichletProfile.profile,t]

theorem agrees : ∀ᵐ x ∂haar,regular x ∧ EqOn (extended x) (ThetaHardyDirichletProfile.profile x) right := by
  filter_upwards [almost_all,ae_all_iff.mpr (fun n => ThetaHardyProfileBoundaryValues.agrees (excess_pos n))] with x hx hv
  refine ⟨hx,?_⟩
  have hol := (analytic_off hx).mono (show right⊆region \ {1} by
    intro s h
    refine ⟨within h,?_⟩
    rintro rfl
    exact (lt_irrefl 1) (show (1:ℝ)<1 from h))
  apply hol.eqOn_of_preconnected_of_mem_closure (ThetaHardyDirichletProfile.analytic x)
    (convex_halfSpace_re_gt 1).isPreconnected (z₀:=(2:ℂ)) (by norm_num [right])
  exact mem_closure_of_tendsto accumulates (Eventually.of_forall fun n => ⟨sample_eq (excess_pos n) (hv n),sample_ne n⟩)

#print axioms analytic_part
#print axioms analytic_off
#print axioms agrees
end Arxiv.«2501.03234».ThetaHardyProfileContinuation
