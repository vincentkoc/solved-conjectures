import Mathlib

/-! # The first-order deficit in the density of independent directions -/

open scoped Pointwise

open Finset Filter
open scoped BigOperators Topology

namespace Green51ReciprocalCubes

noncomputable def regularRatio (s q : ℕ) : ℝ :=
  ∏ i ∈ range s,(1-(2:ℝ)^i/q)

theorem ratio_one (s : ℕ) : Tendsto (fun q => regularRatio s q) atTop (𝓝 1) := by
  induction s with
  | zero => simp [regularRatio]
  | succ s ih =>
    have f : Tendsto (fun q : ℕ => 1-(2:ℝ)^s/q) atTop (𝓝 1) := by
      simpa using (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_const_div_atTop_nhds_zero_nat ((2:ℝ)^s))
    simpa only [regularRatio,prod_range_succ,mul_one] using ih.mul f

theorem ratio_loss (s : ℕ) :
    Tendsto (fun q : ℕ => (q:ℝ)*(1-regularRatio s q)) atTop (𝓝 ((2:ℝ)^s-1)) := by
  induction s with
  | zero => simp [regularRatio,tendsto_const_nhds]
  | succ s ih =>
    have step := ih.add ((tendsto_const_nhds (x := (2:ℝ)^s)).mul (ratio_one s))
    have lim : (2:ℝ)^s-1+2^s*1=2^(s+1)-1 := by rw [pow_succ];ring
    rw [lim] at step
    apply step.congr'
    filter_upwards [eventually_ge_atTop (1:ℕ)] with q hq
    have nz : (q:ℝ)≠0 := by exact_mod_cast (show q≠0 by omega)
    change (q:ℝ)*(1-regularRatio s q)+2^s*regularRatio s q=q*(1-regularRatio (s+1) q)
    rw [show regularRatio (s+1) q=regularRatio s q*(1-2^s/(q:ℝ)) by simp [regularRatio,prod_range_succ]]
    field_simp [nz]
    ring

end Green51ReciprocalCubes

#print axioms Green51ReciprocalCubes.ratio_one
#print axioms Green51ReciprocalCubes.ratio_loss
