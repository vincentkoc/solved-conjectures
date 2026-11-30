import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic

/-! # First-order logarithmic asymptotics for replicated multiplicities -/

open Filter Real
open scoped Topology
namespace Arxiv.«1609.08688».TypeClasses

noncomputable def logMass (a : ℕ) : ℝ := (a:ℝ)*log a

/-- The linear term cancels in the balanced joint and marginal multiplicities. -/
theorem centered_factorial (a : ℕ) :
    Tendsto (fun r : ℕ => log ((a*r).factorial : ℝ)/r - (a:ℝ)*(log r-1))
      atTop (𝓝 (logMass a)) := by
  by_cases ha : a = 0
  · simp [ha,logMass]
  have ap : 0 < a := Nat.pos_of_ne_zero ha
  have ap' : 0 < (a:ℝ) := by exact_mod_cast ap
  have hr : Tendsto (fun r : ℕ => (r:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hm : Tendsto (fun r : ℕ => a*r) atTop atTop := tendsto_id.const_mul_atTop' ap
  have hst := ((Stirling.tendsto_stirlingSeq_sqrt_pi.comp hm).log (by positivity)).div_atTop hr
  have hlog : Tendsto (fun r : ℕ => log (r:ℝ)/(r:ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hr
  have hc := tendsto_const_div_atTop_nhds_zero_nat (log (2*(a:ℝ)))
  have hlim := (hst.add ((hc.add hlog).const_mul (1/2 : ℝ))).add
    (tendsto_const_nhds (x:=logMass a))
  simp only [zero_add,mul_zero] at hlim
  apply hlim.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with r rp
  have rp' : 0 < (r:ℝ) := by exact_mod_cast rp
  dsimp [Function.comp_def,logMass]
  rw [Stirling.log_stirlingSeq_formula,Nat.cast_mul,← mul_assoc (2:ℝ),
    Real.log_mul (by positivity) rp'.ne',Real.log_div (by positivity) (by positivity),
    Real.log_mul ap'.ne' rp'.ne',Real.log_exp]
  field_simp
  <;> ring

end Arxiv.«1609.08688».TypeClasses

#print axioms Arxiv.«1609.08688».TypeClasses.centered_factorial
