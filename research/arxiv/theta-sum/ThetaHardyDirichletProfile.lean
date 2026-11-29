import ThetaHardyPowerIdentity
import Mathlib.NumberTheory.LSeries.Injectivity
import Mathlib.NumberTheory.LSeries.Deriv

/-! The signed Hardy power profile is an analytic Dirichlet series on the open half-plane Re(s)>1. -/
noncomputable section
open Finset Filter Real Topology
namespace Arxiv.«2501.03234».ThetaHardyDirichletProfile
open ThetaProfiniteUnits ThetaHardyPowerFunction ThetaHardyPowerReflection ThetaSignedExtremeSpectrum

def product (z : ℕ × ℕ) := z.1*z.2
def amplitude (x : G) (z : ℕ × ℕ) := if primitive z then cylindrical z x else 0
def coefficient (x : G) (n : ℕ) : ℝ := ∑' z : product ⁻¹' {n}, amplitude x z
def complexCoeff (x : G) (n : ℕ) : ℂ := coefficient x n
def profile (x : G) (s : ℂ) := LSeries (complexCoeff x) s

lemma fiber_value (x : G) (n : ℕ) (d : ℝ) :
    (∑' z : product ⁻¹' {n}, term d z x)=coefficient x n * (1/(n : ℝ))^(1+d) := by
  unfold coefficient
  rw [← tsum_mul_right]
  apply tsum_congr
  intro z
  have h : z.val.1*z.val.2=n := z.property
  unfold term amplitude weight
  split_ifs <;> simp [h]

theorem real_sum (x : G) {s : ℝ} (hs : 1<s) :
    HasSum (fun n : ℕ => coefficient x n*(1/(n : ℝ))^s) (mark (s-1) x) := by
  have h := (summable_term (by linarith : 0<s-1) x).hasSum.tsum_fiberwise product
  simpa only [fiber_value,show 1+(s-1)=s by ring,mark] using h

theorem bridge (x : G) {s : ℝ} (hs : 1<s) :
    LSeriesHasSum (complexCoeff x) s (mark (s-1) x : ℝ) := by
  have h := Complex.hasSum_ofReal.mpr (real_sum x hs)
  apply h.congr_fun
  intro n
  by_cases hn : n=0
  · subst n
    simp [LSeries.term,Real.zero_rpow (by linarith : s≠0)]
  · rw [LSeries.term_def,if_neg hn]
    unfold complexCoeff
    push_cast
    rw [one_div,inv_rpow (Nat.cast_nonneg n),Complex.ofReal_inv,Complex.ofReal_cpow (Nat.cast_nonneg n)]
    simp [div_eq_mul_inv]

theorem abscissa (x : G) : LSeries.abscissaOfAbsConv (complexCoeff x) ≤ 1 := by
  exact LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable (x:=(1:ℝ))
    (fun s hs => (bridge x hs).LSeriesSummable)

theorem analytic (x : G) : AnalyticOnNhd ℂ (profile x) {s : ℂ | 1<s.re} := by
  apply (LSeries_analyticOnNhd (complexCoeff x)).mono
  intro s hs
  change LSeries.abscissaOfAbsConv _ < (s.re : EReal)
  exact (abscissa x).trans_lt (by exact_mod_cast hs : (1:EReal)<s.re)

theorem recover {x y : G} (h : (fun s : ℝ => profile x s) =ᶠ[atTop] fun s => profile y s)
    {n : ℕ} (hn : n≠0) : coefficient x n=coefficient y n := by
  apply Complex.ofReal_injective
  exact LSeries.eq_of_LSeries_eventually_eq ((abscissa x).trans_lt (show (1:EReal)<⊤ from EReal.coe_lt_top (1:ℝ))) ((abscissa y).trans_lt (show (1:EReal)<⊤ from EReal.coe_lt_top (1:ℝ))) h hn

#print axioms real_sum
#print axioms bridge
#print axioms analytic
#print axioms recover
end Arxiv.«2501.03234».ThetaHardyDirichletProfile
