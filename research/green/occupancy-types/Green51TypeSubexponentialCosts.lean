import Green51ConditionedTypeBound
import Green51EmpiricalMassPolynomial
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Uniform subexponential conditioning and multiplicity costs -/

open scoped Pointwise

open Finset Real Filter
namespace Green51OccupancyTypes
open scoped Classical Topology

theorem absorb_polynomial (C : ℝ) (d : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ b : ℕ in atTop,C*(b:ℝ)^d≤exp (ε*b) := by
  have grow := (tendsto_exp_mul_div_rpow_atTop (d:ℝ) ε ep).comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  filter_upwards [grow.eventually_ge_atTop C,eventually_gt_atTop (0:ℕ)] with b hb bp
  simp only [Function.comp_apply,Real.rpow_natCast] at hb
  exact (le_div_iff₀ (pow_pos (by positivity) d)).mp hb

theorem upper_cost {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ b : ℕ in atTop,(Stirling.stirlingSeq 1)^2*sqrt (2*b)≤ sqrt π*exp (ε*b) := by
  filter_upwards [absorb_polynomial (2*(Stirling.stirlingSeq 1)^2/sqrt π) 1 ep,eventually_gt_atTop (0:ℕ)] with b hb bp
  have br : (1:ℝ)≤b := by exact_mod_cast bp
  have bound : sqrt (2*(b:ℝ))≤2*b := by
    apply (sqrt_le_iff).mpr
    constructor <;> nlinarith [sq_nonneg ((b:ℝ)-1)]
  rw [pow_one] at hb
  have hp : 0< sqrt π := by positivity
  have eq : 2*(Stirling.stirlingSeq 1)^2/sqrt π*b=(2*(Stirling.stirlingSeq 1)^2*b)/sqrt π := by ring
  rw [eq] at hb
  exact (mul_le_mul_of_nonneg_left bound (sq_nonneg _)).trans (by linarith only [(div_le_iff₀ hp).mp hb])

theorem lower_cost (d : ℕ) {ε : ℝ} (ep : 0<ε) :
    ∀ᶠ b : ℕ in atTop,∀ r≤d,(factor_bound b)^r≤exp (ε*b) := by
  let C := 1+2*|Stirling.stirlingSeq 1|
  have C1 : 1≤C := by dsimp [C];linarith only [abs_nonneg (Stirling.stirlingSeq 1)]
  filter_upwards [absorb_polynomial ((2*C)^d) d ep,eventually_gt_atTop (0:ℕ)] with b hb bp r rd
  have br : (1:ℝ)≤b := by exact_mod_cast bp
  have small : factor_bound b≤(2*C)*b := by change C*(_+1)≤_;nlinarith only [mul_nonneg (show 0≤C by linarith) (sub_nonneg.mpr br)]
  have big : 1≤factor_bound b := by change 1≤C*(_+1);exact one_le_mul_of_one_le_of_one_le C1 (by linarith)
  exact (pow_le_pow_right₀ big rd).trans ((pow_le_pow_left₀ (by linarith) small d).trans (by simpa only [mul_pow] using hb))

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.absorb_polynomial
#print axioms Green51OccupancyTypes.upper_cost
#print axioms Green51OccupancyTypes.lower_cost
