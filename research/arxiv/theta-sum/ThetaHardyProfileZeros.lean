import ThetaHardyProfileSeparation
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! The coincidence degrees of two different Hardy Dirichlet profiles are isolated. -/
noncomputable section
open Filter Topology MeasureTheory
namespace Arxiv.«2501.03234».ThetaHardyProfileZeros
open ThetaHardyDirichletProfile ThetaHardyProfileSeparation ThetaHardyPowerFunction ThetaProfiniteUnits

def argument (d : ℝ) : ℂ := (d+1 : ℝ)
lemma eval_real (x : G) {d : ℝ} (hd : 0<d) : profile x (argument d)=(mark d x : ℂ) := by
  simpa only [argument,profile,add_sub_cancel_right] using (bridge x (show 1<d+1 by linarith)).LSeries_eq

lemma punctured (d : ℝ) : Tendsto argument (𝓝[≠] d) (𝓝[≠] argument d) := by
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨(show Continuous argument by unfold argument; fun_prop).continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
  filter_upwards [self_mem_nhdsWithin] with t ht
  change argument t≠argument d
  intro h
  have := Complex.ofReal_injective h
  apply ht
  change t+1=d+1 at this
  exact add_right_cancel this

theorem isolated {x y : G} (hdiff : ∃ n, sign n y≠sign n x) {d : ℝ} (hd : 0<d) :
    ∀ᶠ t in 𝓝[≠] d, mark t x≠mark t y := by
  by_contra hn
  simp only [not_eventually,not_not] at hn
  have pos : ∀ᶠ t in 𝓝[≠] d, 0<t := (lt_mem_nhds hd).filter_mono nhdsWithin_le_nhds
  have h := (punctured d).frequently (p:=fun s => profile x s=profile y s)
    ((hn.and_eventually pos).mono (fun t ⟨eq,ht⟩ => by simp only [eval_real _ ht,eq]))
  have conn : IsPreconnected {s : ℂ | 1<s.re} := (convex_halfSpace_gt Complex.reLm.isLinear (1:ℝ)).isPreconnected
  have mem : argument d∈{s : ℂ | 1<s.re} := by change 1<d+1;linarith
  have eq := (analytic x).eqOn_of_preconnected_of_frequently_eq (analytic y) conn mem h
  have ev : (fun s : ℝ => profile x s) =ᶠ[atTop] fun s => profile y s := by
    filter_upwards [eventually_gt_atTop (1:ℝ)] with t ht
    exact eq ht
  obtain ⟨n,hn⟩ := hdiff
  have coeff := recover ev (isPrime n).ne_zero
  rw [ThetaHardyPrimeBits.coefficient_prime (isPrime n) (odd n),
      ThetaHardyPrimeBits.coefficient_prime (isPrime n) (odd n)] at coeff
  exact hn (add_right_cancel coeff).symm

theorem almost_sure {d : ℝ} (hd : 0<d) :
    ∀ᵐ z : G×G ∂haar.prod haar, ∀ᶠ t in 𝓝[≠] d, mark t z.1≠mark t z.2 := by
  filter_upwards [pair_distinct] with z hz using isolated hz hd

#print axioms isolated
#print axioms almost_sure
end Arxiv.«2501.03234».ThetaHardyProfileZeros
