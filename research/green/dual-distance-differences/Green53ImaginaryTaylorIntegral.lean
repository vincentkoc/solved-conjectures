import CunninghamFiniteTransforms
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Taylor remainder on the imaginary axis -/

open scoped Pointwise

namespace Green53DualDistancePairs
open Finset Set MeasureTheory CunninghamChain.OrbitMoments
open scoped Interval
noncomputable section

private def line (z:ℂ) (x:ℝ) := Complex.exp (z*(x:ℂ))

private theorem line_diff (z:ℂ) (k:ℕ) : ContDiff ℝ k (line z) := by
  change ContDiff ℝ k (fun x:ℝ=>Complex.exp (z*Complex.ofRealCLM x))
  fun_prop

theorem phase_derivatives (z:ℂ) (k:ℕ) :
    iteratedDeriv k (line z)=fun x=>z^k*line z x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ,ih]
    ext x
    have castD := Complex.ofRealCLM.hasDerivAt (x:=x)
    have inner := castD.const_mul z
    have step := (inner.cexp).const_mul (z^k)
    simpa [line,pow_succ,mul_assoc,mul_comm,mul_left_comm] using step.deriv

private theorem within_line (z:ℂ) (k:ℕ) {x:ℝ} (hx:x∈uIcc (0:ℝ) 1) :
    iteratedDerivWithin k (line z) (uIcc 0 1) x=z^k*line z x := by
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_uIcc (by norm_num))
    (line_diff z k).contDiffAt hx,phase_derivatives]

theorem taylor_unit_interval (u:ℝ) (n:ℕ) :
    ‖phase u-∑ k∈range (n+1),coeff k*(u:ℂ)^k‖≤|u|^(n+1)/((n+1).factorial:ℝ) := by
  let z := Complex.I*(u:ℂ)
  have normZ : ‖z‖=|u| := by simp [z]
  have normE (x:ℝ) : ‖line z x‖=1 := by simp [line,z,Complex.norm_exp]
  have poly : taylorWithinEval (line z) n (uIcc 0 1) 0 1=
      ∑ k∈range (n+1),coeff k*(u:ℂ)^k := by
    rw [taylor_within_apply]
    apply sum_congr rfl
    intro k _
    rw [within_line _ _ left_mem_uIcc]
    simp [coeff,line,z,Complex.real_smul,mul_pow,div_eq_inv_mul,mul_comm,mul_left_comm,mul_assoc]
  have rem := taylor_integral_remainder (n:=n) (x₀:=0) (x:=1) (line_diff z (n+1)).contDiffOn
  have one : line z 1=phase u := by simp [line,z,phase]
  rw [poly,one] at rem
  rw [rem]
  apply (intervalIntegral.norm_integral_le_integral_norm (by norm_num : (0:ℝ)≤1)).trans
  have normEq : ∀ x∈uIcc (0:ℝ) 1,
      ‖((1-x)^n/(n.factorial:ℝ)) • iteratedDerivWithin (n+1) (line z) (uIcc 0 1) x‖=
      (1-x)^n*(|u|^(n+1)/(n.factorial:ℝ)) := by
    intro x hx
    have le : x≤1 := (uIcc_of_le (by norm_num : (0:ℝ)≤1) ▸ hx).2
    rw [within_line _ _ hx,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity),
      norm_mul,norm_pow,normZ,normE,mul_one]
    ring
  rw [intervalIntegral.integral_congr normEq,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_comp_sub_left (fun x:ℝ=>x^n) 1]
  simp only [sub_self,sub_zero,integral_pow,one_pow,zero_pow (Nat.succ_ne_zero n),Nat.factorial_succ]
  push_cast
  exact le_of_eq (by simp only [div_eq_mul_inv,mul_inv_rev]; ring)

theorem imaginary_taylor : ImaginaryTaylor := by
  intro u n
  cases n with
  | zero => simp [phase_norm]
  | succ n => exact taylor_unit_interval u n

end
end Green53DualDistancePairs

#print axioms Green53DualDistancePairs.phase_derivatives
#print axioms Green53DualDistancePairs.taylor_unit_interval
#print axioms Green53DualDistancePairs.imaginary_taylor
