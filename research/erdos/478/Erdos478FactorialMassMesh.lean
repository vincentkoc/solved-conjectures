import Erdos478ArithmeticPairMass
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

open Filter
open scoped Topology

namespace Erdos478.FiberLogSurvival

noncomputable def mesh (p : ℕ) : ℝ := Real.sqrt (factorialMass p) / ((p-1 : ℕ) : ℝ)

theorem factorial_mesh_sq {p : ℕ} (prime : p.Prime) :
    mesh p ^ 2 ≤ 10 / Real.sqrt ((p-1 : ℕ) : ℝ) := by
  let N := p-1
  have pn : (0 : ℝ) < N := by exact_mod_cast (show 0 < p-1 by have := prime.two_le;omega)
  have root : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr pn
  have natcap : ((N.sqrt : ℕ) : ℝ) ≤ Real.sqrt (N : ℝ) := by
    apply Real.le_sqrt_of_sq_le
    exact_mod_cast Nat.sqrt_le' N
  have energy : (factorialMass p : ℝ) ≤ 10*(N : ℝ)*N.sqrt := by exact_mod_cast (factorial_pair_bounds prime).2
  have cap := energy.trans (mul_le_mul_of_nonneg_left natcap (by positivity))
  change (Real.sqrt (factorialMass p)/(N : ℝ))^2 ≤ 10/Real.sqrt (N : ℝ)
  rw [div_pow,Real.sq_sqrt (Nat.cast_nonneg _),div_le_div_iff₀ (sq_pos_of_pos pn) root]
  calc
    _ ≤ 10*N*Real.sqrt (N:ℝ)*Real.sqrt (N:ℝ) := mul_le_mul_of_nonneg_right cap root.le
    _ = _ := by rw [mul_assoc (10*(N : ℝ)),←sq,Real.sq_sqrt pn.le];ring

theorem factorial_mesh_zero (p : ℕ → ℕ) (grow : Tendsto p atTop atTop) (prime : ∀ᶠ n in atTop, (p n).Prime) :
    Tendsto (fun n => mesh (p n)) atTop (𝓝 0) := by
  have Ngrow : Tendsto (fun n => p n-1) atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    filter_upwards [grow.eventually_ge_atTop (b+1)] with n hn
    omega
  have bound := (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp Ngrow)).const_div_atTop 10
  have squared : Tendsto (fun n => mesh (p n)^2) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds bound
    · exact Eventually.of_forall fun n => sq_nonneg _
    · exact prime.mono fun n h => factorial_mesh_sq h
  have nonneg (n : ℕ) : 0 ≤ mesh (p n) := by unfold mesh;positivity
  have out := (Real.continuous_sqrt.tendsto 0).comp squared
  simpa only [Function.comp_def,Real.sqrt_sq (nonneg _),Real.sqrt_zero] using out

end Erdos478.FiberLogSurvival

#print axioms Erdos478.FiberLogSurvival.factorial_mesh_sq
#print axioms Erdos478.FiberLogSurvival.factorial_mesh_zero
