import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Summable dyadic reciprocal bounds from a two-logarithm saving
in the relative number of exceptional primes. -/
namespace CunninghamChain.OrbitConcentration
open Finset Filter Real Topology
noncomputable section

theorem logarithmic_majorant : Summable (fun n : ℕ => 1/((n:ℝ)*(log n)^2)) := by
  let f := fun n : ℕ => 1/((n:ℝ)*(log n)^2)
  refine (summable_condensed_iff_of_eventually_nonneg (f:=f) (Eventually.of_forall fun n => by dsimp [f];positivity) ?_).mp ?_
  · filter_upwards [eventually_ge_atTop 2] with n hn
    dsimp only [f]
    have two : (1:ℝ)<n := by exact_mod_cast (show 1<n by omega)
    apply one_div_le_one_div_of_le (mul_pos (by linarith) (pow_pos (log_pos two) _))
    gcongr <;> simp
  · have h := (Real.summable_nat_pow_inv (p:=2)).mpr (by decide)
    apply (h.mul_left ((log 2)^2)⁻¹).congr
    intro k
    simp only [f,Nat.cast_pow,Nat.cast_ofNat,log_pow,mul_pow,one_div,mul_inv_rev]
    field_simp

theorem counting_scale : ∃ C : ℝ,0<C ∧ ∀ᶠ x : ℕ in atTop,
    (x.primeCounting:ℝ)*log x≤C*x := by
  refine ⟨2*log 4+1,by positivity,?_⟩
  have small := isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (small.bound zero_lt_one),eventually_ge_atTop 2] with x logsmall hx
  have gt : (1:ℝ)<x := by exact_mod_cast (show 1<x by omega)
  have lg := log_pos gt
  have pi := Chebyshev.pi_le_log4_mul_div gt
  rw [Nat.floor_natCast,log_sqrt (by positivity)] at pi
  have lo : log (x:ℝ)≤sqrt x := by
    simpa only [Real.norm_eq_abs,abs_of_pos lg,abs_of_nonneg (rpow_nonneg (Nat.cast_nonneg _) _),one_mul,Real.sqrt_eq_rpow] using logsmall
  have a := mul_le_mul_of_nonneg_right pi lg.le
  have eq : (log 4*(x:ℝ)/(log x/2))*log x=2*log 4*x := by field_simp
  rw [add_mul,eq] at a
  have rt := mul_le_mul_of_nonneg_left lo (sqrt_nonneg (x:ℝ))
  rw [Real.mul_self_sqrt (by positivity)] at rt
  linarith

#print axioms logarithmic_majorant
#print axioms counting_scale
end
end CunninghamChain.OrbitConcentration
