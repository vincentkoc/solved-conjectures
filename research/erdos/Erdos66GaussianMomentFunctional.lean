import Erdos66ExponentialTests
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Algebra.Polynomial.Eval.Degree

/-! The half-line Gaussian converts monomial tests into inverse square
roots. Its sharp cutoff has mass equal to the length of the interval. -/

open Real Polynomial MeasureTheory Set Finset Erdos66ExponentialTests

namespace Erdos66GaussianMomentFunctional

noncomputable def node (x : ℝ) := exp (-(x^2))
noncomputable def test (p : ℝ[X]) (x : ℝ) := node x * p.eval (node x)
noncomputable def value (p : ℝ[X]) := ∫ x in Ioi (0:ℝ), test p x

theorem node_mem (x : ℝ) : node x ∈ Icc (0:ℝ) 1 :=
  ⟨(exp_pos _).le, exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg x))⟩

theorem expand (p : ℝ[X]) (x : ℝ) :
    test p x = ∑ k∈range (p.natDegree+1), p.coeff k * exp (-((k:ℝ)+1)*x^2) := by
  rw [test,eval_eq_sum_range,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [node,←exp_nat_mul]
  calc
    _ = p.coeff k * (exp (-(x^2)) * exp (k * -(x^2))) := by ring
    _ = _ := by rw [←exp_add];congr 2;ring

theorem integrable_test (p : ℝ[X]) : Integrable (test p) := by
  simp_rw [funext (expand p)]
  apply integrable_finsetSum
  intro k _
  exact (integrable_exp_neg_mul_sq (show 0<(k:ℝ)+1 by positivity)).const_mul _

theorem evaluate (p : ℝ[X]) :
    value p = ∑ k∈range (p.natDegree+1), p.coeff k * (sqrt (π/((k:ℝ)+1))/2) := by
  unfold value
  simp_rw [funext (expand p)]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro k _
    rw [integral_const_mul, integral_gaussian_Ioi]
  · intro k _
    exact ((integrable_exp_neg_mul_sq (show 0<(k:ℝ)+1 by positivity)).const_mul _).integrableOn

open scoped Classical in
noncomputable def spike (s x : ℝ) := (Ioc 0 s).indicator (fun _ => (1:ℝ)) x

theorem spike_integrable (s : ℝ) : Integrable (spike s) := by
  apply (integrable_indicator_iff measurableSet_Ioc).mpr
  simp

theorem spike_value {s : ℝ} (hs : 0 ≤ s) :
    (∫ x in Ioi (0:ℝ), spike s x) = s := by
  unfold spike
  rw [setIntegral_indicator measurableSet_Ioc]
  have e : Ioi (0:ℝ) ∩ Ioc 0 s = Ioc 0 s := inter_eq_right.mpr (fun _ h => h.1)
  simp [e, volume_real_Ioc_of_le hs]

theorem step_node {s x : ℝ} (hs : 0≤s) (hx : 0<x) :
    step (node s) (node x) = spike s x := by
  have e : node s≤node x ↔ x≤s := by
    rw [node,node,exp_le_exp]
    constructor <;> intro h <;> nlinarith only [h,hs,hx,sq_nonneg (x-s)]
  classical
  by_cases h : x≤s <;> simp [step,spike,e,h,hx,Set.mem_Ioc]

end Erdos66GaussianMomentFunctional
