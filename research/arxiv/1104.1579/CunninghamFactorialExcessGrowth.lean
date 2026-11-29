import CunninghamFactorialGrowthRate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Exponential growth of the fixed divisor relative to the primitive-root
part of the factorial, without an Artin or zeta hypothesis. -/
namespace CunninghamChain.PairedFixedDivisor
open Real Filter
open scoped Topology
noncomputable section

theorem factorial_excess_growth :
    Tendsto (fun k : ℕ => log (excessFactor k)/k) atTop (𝓝 liftingConstant) := by
  have cast := tendsto_natCast_atTop_atTop (R:=ℝ)
  have sq := Real.tendsto_sqrt_atTop.comp cast
  have const := tendsto_const_nhds (x:=(1+log 2:ℝ)) |>.div_atTop sq
  have logs : Tendsto (fun k : ℕ => log k/sqrt k) atTop (𝓝 0) := by
    simpa [sqrt_eq_rpow,Function.comp_def] using
      ((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/2)).tendsto_div_nhds_zero.comp cast)
  have top : Tendsto (fun k : ℕ => 42*((1+log 2+log k)/sqrt k)) atTop (𝓝 0) := by
    simpa [add_div,Function.comp_def] using (const.add logs).const_mul 42
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top
  · exact Eventually.of_forall fun _ => norm_nonneg _
  · filter_upwards [eventually_ge_atTop 1] with k hk
    have pos : (0:ℝ)<k := Nat.cast_pos.mpr hk
    have sp := sqrt_pos.mpr pos
    have h := factorial_growth_rate hk
    have logadd : log (k+1:ℕ) ≤ log 2+log k := by
      rw [←log_mul (by norm_num) pos.ne']
      apply log_le_log (Nat.cast_pos.mpr (Nat.succ_pos _))
      push_cast
      linarith [show (1:ℝ) ≤ k by exact_mod_cast hk]
    rw [Real.norm_eq_abs,show log (excessFactor k)/k-liftingConstant=
        (log (excessFactor k)-k*liftingConstant)/k by field_simp,
      abs_div,abs_of_pos pos]
    calc
      _ ≤ (42*sqrt k*(1+log (k+1:ℕ)))/k := div_le_div_of_nonneg_right h pos.le
      _ = 42*((1+log (k+1:ℕ))/sqrt k) := by
        field_simp; nlinarith [sq_sqrt pos.le]
      _ ≤ _ := by
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        exact div_le_div_of_nonneg_right (by linarith) sp.le

theorem factorial_excess_root :
    Tendsto (fun k : ℕ => (excessFactor k:ℝ)^(1/(k:ℝ))) atTop (𝓝 (exp liftingConstant)) := by
  apply (Real.continuous_exp.tendsto liftingConstant |>.comp factorial_excess_growth).congr
  intro k
  have eq := Nat.div_mul_cancel (factorialPart_dvd_fixed k)
  have nz : excessFactor k≠0 := by
    intro zero
    change excessFactor k*factorialPart k=fixedDivisor k at eq
    rw [zero,zero_mul] at eq
    exact (fixed_positive k).ne' eq.symm
  rw [Real.rpow_def_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero nz))]
  simp [div_eq_mul_inv]

#print axioms factorial_excess_root
#print axioms factorial_excess_growth
end
end CunninghamChain.PairedFixedDivisor
