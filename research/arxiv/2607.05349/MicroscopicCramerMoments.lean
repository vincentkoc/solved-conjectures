import MicroscopicDeterminantMoments

/-! Cramer's rule for each physical weight. Its numerator is an exponential sum
over permutations with the distance contribution of one column omitted. -/

open Matrix Finset Real

namespace Arxiv.«2607.05349».MomentTest

variable {X : Type*} [Fintype X] [DecidableEq X] [MetricSpace X]

noncomputable def freqAt (i : X) (σ : Equiv.Perm X) : ℝ :=
  -∑ j, if j = i then 0 else dist (σ j) j

noncomputable def numerator (i : X) (t : ℝ) := ((similarityMatrix X t).updateCol i 1).det

theorem weighting_ratio (i : X) (t : ℝ) :
    weighting X t i = numerator i t / (similarityMatrix X t).det := by
  rw [weighting, Matrix.inv_def, Matrix.smul_mulVec, Ring.inverse_eq_inv]
  change _ * ((similarityMatrix X t).adjugate *ᵥ (1 : X → ℝ)) i = _
  rw [← Matrix.cramer_eq_adjugate_mulVec, Matrix.cramer_apply, div_eq_inv_mul]
  rfl

theorem numerator_expansion (i : X) (t : ℝ) :
    numerator i t = ∑ σ : Equiv.Perm X, sgn σ * exp (freqAt i σ * t) := by
  rw [numerator, det_apply']
  apply sum_congr rfl
  intro σ _
  congr 1
  have entry (j : X) : ((similarityMatrix X t).updateCol i 1) (σ j) j =
      exp (-t * (if j = i then 0 else dist (σ j) j)) := by
    by_cases h : j = i <;> simp [h, similarityMatrix]
  simp_rw [entry]
  rw [← Real.exp_sum]
  congr 1
  rw [← mul_sum, freqAt]
  ring

theorem numerator_jet (i : X) (k : ℕ) :
    iteratedDeriv k (numerator i) 0 = ∑ σ : Equiv.Perm X, sgn σ * (freqAt i σ)^k := by
  rw [show numerator i = _ from funext (numerator_expansion i)]
  rw [iteratedDeriv_fun_sum (f := fun (σ : Equiv.Perm X) t => sgn σ * exp (freqAt i σ * t))
    (fun _ _ => by fun_prop)]
  apply sum_congr rfl
  intro σ _
  rw [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul]
  simp

theorem numerator_analytic (i : X) : AnalyticAt ℝ (numerator i) 0 := by
  rw [show numerator i = _ from funext (numerator_expansion i)]
  exact Finset.analyticAt_fun_sum _ fun _ _ => by fun_prop

theorem det_analytic : AnalyticAt ℝ (fun t => (similarityMatrix X t).det) 0 := by
  simp_rw [det_expansion]
  exact Finset.analyticAt_fun_sum _ fun _ _ => by fun_prop

#print axioms Arxiv.«2607.05349».MomentTest.weighting_ratio
#print axioms Arxiv.«2607.05349».MomentTest.numerator_expansion
#print axioms Arxiv.«2607.05349».MomentTest.numerator_jet
#print axioms Arxiv.«2607.05349».MomentTest.numerator_analytic
#print axioms Arxiv.«2607.05349».MomentTest.det_analytic

end Arxiv.«2607.05349».MomentTest
