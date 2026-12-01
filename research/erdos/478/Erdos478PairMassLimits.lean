import Erdos478DiffuseFiberBounds

open Filter
open scoped Topology

namespace Erdos478.FiberLogSurvival

theorem rayleigh_of_diffuse {ι : Type*} (I : ℕ → Finset ι) (b : ℕ → ι → ℕ)
    (x A : ℕ → ℝ) (t : ℝ) (hx : ∀ᶠ n in atTop, 0 ≤ x n ∧ x n < 1)
    (ha : ∀ᶠ n in atTop, 0 < A n ∧ ∀ i ∈ I n, (b n i : ℝ) ≤ A n)
    (small : Tendsto x atTop (𝓝 0)) (diffuse : Tendsto (fun n => A n*x n) atTop (𝓝 0))
    (scale : Tendsto (fun n => Real.sqrt (pairMass (I n) (b n))*x n) atTop (𝓝 t)) :
    Tendsto (fun n => bernoulliFree (I n) (b n) (x n)) atTop (𝓝 (Real.exp (-(t^2)/2))) := by
  have energy : Tendsto (fun n => (pairMass (I n) (b n) : ℝ) * (x n)^2) atTop (𝓝 (t^2)) := by
    simpa only [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using scale.pow 2
  have l : Tendsto (fun n => Real.exp (-((pairMass (I n) (b n) : ℝ)*(x n)^2)/(2*(1-x n))))
      atTop (𝓝 (Real.exp (-(t^2)/2))) := by
    have h := energy.neg.div ((tendsto_const_nhds (x := (2:ℝ))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub small)) (by norm_num)
    simpa only [Function.comp_def,Pi.div_apply,sub_zero,add_zero,mul_one] using (Real.continuous_exp.tendsto _).comp h
  have r : Tendsto (fun n => Real.exp (-((pairMass (I n) (b n) : ℝ)*(x n)^2)/(2*(1+A n*x n))))
      atTop (𝓝 (Real.exp (-(t^2)/2))) := by
    have h := energy.neg.div ((tendsto_const_nhds (x := (2:ℝ))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).add diffuse)) (by norm_num)
    simpa only [Function.comp_def,Pi.div_apply,sub_zero,add_zero,mul_one] using (Real.continuous_exp.tendsto _).comp h
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' l r
  · filter_upwards [hx,ha] with n h k using (quadratic_sandwich (I n) (b n) k.1 k.2 h.1 h.2).1
  · filter_upwards [hx,ha] with n h k using (quadratic_sandwich (I n) (b n) k.1 k.2 h.1 h.2).2

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.rayleigh_of_diffuse
