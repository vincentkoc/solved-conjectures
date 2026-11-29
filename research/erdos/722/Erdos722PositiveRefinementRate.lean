import Erdos722RefinementDistancePacking
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-! # A positive exponential packing rate above the local block-inclusion fraction -/
namespace Erdos722.RefinementPacking
open Filter Real
open scoped Topology

theorem exists_rate_parameter {θ ρ : ℝ} (lt : ρ<θ) :
    ∃ s : ℝ,0<s ∧ 1+(exp s-1)*ρ<exp (s*θ) := by
  let f (s : ℝ) := exp (s*θ)-(1+(exp s-1)*ρ)
  have der : HasDerivAt f (θ-ρ) 0 := by
    have a := ((hasDerivAt_id (0:ℝ)).mul_const θ).exp
    have b := (((hasDerivAt_exp (0:ℝ)).sub_const 1).mul_const ρ).const_add 1
    simpa [f,Pi.sub_def] using a.sub b
  have positive := der.tendsto_slope_zero_right.eventually_const_lt (sub_pos.mpr lt)
  obtain ⟨s,pos,h⟩ := ((eventually_mem_nhdsWithin : ∀ᶠ s:ℝ in 𝓝[>] 0,s∈Set.Ioi (0:ℝ)).and positive).exists
  have hs : 0<s := pos
  have h' : 0<s⁻¹*(exp (s*θ)-(1+(exp s-1)*ρ)) := by simpa [f,smul_eq_mul] using h
  exact ⟨s,hs,sub_pos.mp (pos_of_mul_pos_right h' (inv_pos.mpr hs).le)⟩

#print axioms exists_rate_parameter
end Erdos722.RefinementPacking
