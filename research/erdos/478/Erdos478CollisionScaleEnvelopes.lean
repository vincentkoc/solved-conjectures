import Erdos478PairMassLimits

open Filter
open scoped Topology

namespace Erdos478.FiberLogSurvival

theorem bernoulli_envelopes {ι : Type*} (I : ℕ → Finset ι) (b : ℕ → ι → ℕ) (x : ℕ → ℝ) (t : ℝ)
    (hx : ∀ᶠ n in atTop, 0 ≤ x n ∧ x n < 1) (mass : ∀ᶠ n in atTop, 0 < pairMass (I n) (b n))
    (small : Tendsto x atTop (𝓝 0))
    (scale : Tendsto (fun n => Real.sqrt (pairMass (I n) (b n))*x n) atTop (𝓝 t))
    {l u : ℝ} (low : l < Real.exp (-(t^2)/2)) (high : (1+t)*Real.exp (-t) < u) :
    ∀ᶠ n in atTop, l < bernoulliFree (I n) (b n) (x n) ∧ bernoulliFree (I n) (b n) (x n) < u := by
  let V (n : ℕ) := pairMass (I n) (b n)
  have energy : Tendsto (fun n => (V n : ℝ)*(x n)^2) atTop (𝓝 (t^2)) := by
    simpa only [V,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)] using scale.pow 2
  have llim : Tendsto (fun n => Real.exp (-((V n : ℝ)*(x n)^2)/(2*(1-x n))))
      atTop (𝓝 (Real.exp (-(t^2)/2))) := by
    have h := energy.neg.div ((tendsto_const_nhds (x := (2:ℝ))).mul
      ((tendsto_const_nhds (x := (1:ℝ))).sub small)) (by norm_num)
    simpa only [Function.comp_def,Pi.div_apply,sub_zero,mul_one] using (Real.continuous_exp.tendsto _).comp h
  have ulim : Tendsto (fun n => (1+Real.sqrt (V n)*x n)*Real.exp (-(Real.sqrt (V n)*x n)))
      atTop (𝓝 ((1+t)*Real.exp (-t))) :=
    ((tendsto_const_nhds (x := (1:ℝ))).add scale).mul ((Real.continuous_exp.tendsto _).comp scale.neg)
  filter_upwards [hx,mass,llim.eventually_const_lt low,ulim.eventually_lt_const high] with n hh hv hl hu
  have hs : 0 < Real.sqrt (V n) := Real.sqrt_pos.mpr (by exact_mod_cast hv)
  exact ⟨hl.trans_le (quadratic_sandwich (I n) (b n) hs (fun _ hi => fiber_le_sqrt_mass _ _ hi) hh.1 hh.2).1,
    (intrinsic_upper (I n) (b n) hv hh.1 hh.2).trans_lt hu⟩

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.bernoulli_envelopes
