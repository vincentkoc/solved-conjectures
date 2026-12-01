import Erdos66GaussianMomentFunctional

/-! Two explicit-error polynomial tests bracket the sharp cutoff.
Their Gaussian integrals can be made arbitrarily close to one. -/

open Real Polynomial MeasureTheory Set Erdos66ExponentialTests Erdos66GaussianMomentFunctional

namespace Erdos66GaussianCutoffSandwich

theorem antitone_node {a b : ℝ} (ha : 0 ≤ a) (h : a < b) : node b < node a := by
  apply exp_lt_exp.mpr
  nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < b+a by linarith)]

theorem node_integral : (∫ x in Ioi (0:ℝ), node x) = sqrt π / 2 := by
  simpa [node] using integral_gaussian_Ioi 1

theorem node_integrable : Integrable node := by
  change Integrable (fun x : ℝ => exp (-(x^2)))
  simpa using integrable_exp_neg_mul_sq (show (0:ℝ)<1 by norm_num)

theorem sandwich {δ : ℝ} (dp : 0 < δ) (small : δ < 1) :
    ∃ l h : ℝ[X], (∀ u ∈ Icc (0:ℝ) 1,
      u*l.eval u ≤ step (node 1) u ∧ step (node 1) u ≤ u*h.eval u) ∧
      1 - δ*(1+sqrt π) ≤ value l ∧ value h ≤ 1 + δ*(1+sqrt π) := by
  have sp : 0 ≤ 1-δ := by linarith
  obtain ⟨l,_,L⟩ := approximate (a:=node 1) (b:=node (1-δ)) (exp_pos _)
    (antitone_node sp (by linarith)) dp
  obtain ⟨_,h,H⟩ := approximate (a:=node (1+δ)) (b:=node 1) (exp_pos _)
    (antitone_node (by norm_num) (by linarith)) dp
  refine ⟨l,h,fun u hu => ⟨(L u hu).1.2,(H u hu).2.1⟩,?_,?_⟩
  · have lower : (∫ x in Ioi (0:ℝ), spike (1-δ) x - 2*δ*node x) ≤ value l := by
      apply setIntegral_mono_on ((spike_integrable _).sub (node_integrable.const_mul _)).integrableOn
        (integrable_test l).integrableOn measurableSet_Ioi
      intro x hx
      change spike (1-δ) x - 2*δ*node x ≤ test l x
      rw [←step_node sp hx]
      exact (L _ (node_mem x)).1.1
    rw [integral_sub (spike_integrable _).integrableOn (node_integrable.const_mul _).integrableOn,
      spike_value sp,integral_const_mul,node_integral] at lower
    linarith
  · have hp : 0 ≤ 1+δ := by positivity
    have upper : value h ≤ ∫ x in Ioi (0:ℝ), spike (1+δ) x + 2*δ*node x := by
      apply setIntegral_mono_on (integrable_test h).integrableOn
        ((spike_integrable _).add (node_integrable.const_mul _)).integrableOn measurableSet_Ioi
      intro x hx
      change test h x ≤ spike (1+δ) x + 2*δ*node x
      rw [←step_node hp hx]
      exact (H _ (node_mem x)).2.2
    rw [integral_add (spike_integrable _).integrableOn (node_integrable.const_mul _).integrableOn,
      spike_value hp,integral_const_mul,node_integral] at upper
    linarith

end Erdos66GaussianCutoffSandwich
