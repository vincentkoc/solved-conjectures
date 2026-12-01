import Green51UniformCubeCorrelation

/-! # Cancellation against varying phases of bounded degree -/

open scoped Pointwise

open Finset Filter Green51FibreBalance Green51QuarticGraphs
open scoped BigOperators Topology Classical

namespace Green51ReciprocalCubes

theorem mean_trace_vanishes (s : ℕ) (K : ℕ → Type*) [∀ n, Field (K n)] [∀ n, CharP (K n) 2]
    [∀ n, Algebra F (K n)] [∀ n, Fintype (K n)] (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (c : ∀ n,K n) (nonzero : ∀ n,c n≠0) :
    Tendsto (fun n => meanMass (fun y : K n => additive (c n*y⁻¹)) (s+1)) atTop (𝓝 0) := by
  have q := (tendsto_natCast_atTop_atTop (R := ℝ)).comp grow
  have h := (trace_product_limit s K grow c nonzero).div_atTop q
  simpa only [meanMass,mass,pow_succ (Fintype.card _:ℝ) (s+1),div_div,Function.comp_apply] using h

theorem uniform_phase_cancellation (s : ℕ) (K : ℕ → Type*) [∀ n, Field (K n)] [∀ n, CharP (K n) 2]
    [∀ n, Algebra F (K n)] [∀ n, Fintype (K n)] (grow : Tendsto (fun n => Fintype.card (K n)) atTop atTop)
    (c : ∀ n,K n) (nonzero : ∀ n,c n≠0) (g : ∀ n,K n → ℤ)
    (flat : ∀ n h x,cubeProduct (g n) (s+1) h x=1) :
    Tendsto (fun n => ((∑ x : K n,additive (c n*x⁻¹)*g n x:ℤ):ℝ)/(Fintype.card (K n):ℝ)) atTop (𝓝 0) := by
  have h := mean_trace_vanishes s K grow c nonzero
  rw [Metric.tendsto_nhds]
  intro ε he
  have small := h.eventually_lt_const (pow_pos he (2^(s+1)))
  filter_upwards [small] with n hn
  rw [Real.dist_eq,sub_zero]
  by_contra! large
  have bound := phase_bound (fun y : K n => additive (c n*y⁻¹)) (g n) s (flat n)
  exact (not_lt_of_ge (pow_le_pow_left₀ he.le large (2^(s+1)))) (bound.trans_lt hn)

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.mean_trace_vanishes
#print axioms Green51ReciprocalCubes.uniform_phase_cancellation
