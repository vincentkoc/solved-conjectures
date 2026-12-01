import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Tactic

/-! A shifted Chebyshev polynomial separates the first integer from
the following square-length interval at degree twice its square root. -/
namespace Erdos478.ProfileRecovery
open Polynomial Polynomial.Chebyshev

theorem chebyshev_weight_bound (n : ℕ) {y : ℝ} (lo : -1≤y) (hi : y≤1) :
    ((U ℝ n).eval y)^2*(1-y^2)≤1 := by
  let θ := Real.arccos y
  have hy : Real.cos θ=y := Real.cos_arccos lo hi
  have ident := U_real_cos θ (n:ℤ)
  rw [hy] at ident
  have trig := Real.sin_sq_add_cos_sq θ
  rw [hy] at trig
  have small := Real.abs_sin_le_one (((n:ℤ)+1:ℝ)*θ)
  rw [←ident] at small
  have sq := (sq_le_one_iff_abs_le_one _).mpr small
  calc
    _ = ((U ℝ n).eval y*Real.sin θ)^2 := by rw [mul_pow];nlinarith
    _ ≤ 1 := sq

noncomputable def profileKernel (s a : ℕ) : ℝ[X] :=
  C ((2*(s:ℝ)+1)⁻¹) * (U ℝ (2*s:ℕ)).comp (1-(X-C (a:ℝ))*C ((s:ℝ)^2)⁻¹)

theorem kernel_value (s a : ℕ) : (profileKernel s a).eval (a:ℝ)=1 := by
  simp [profileKernel,U_eval_one]
  exact inv_mul_cancel₀ (by positivity)

theorem kernel_degree (s a : ℕ) : (profileKernel s a).natDegree≤2*s := by
  unfold profileKernel
  apply (natDegree_C_mul_le _ _).trans
  rw [natDegree_comp,natDegree_U_natCast]
  have lin : (X-C (a:ℝ)).natDegree≤1 := (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
  have sc := (natDegree_mul_C_le (X-C (a:ℝ)) (((s:ℝ)^2)⁻¹)).trans lin
  have aff := (natDegree_sub_le (1:ℝ[X]) ((X-C (a:ℝ))*C (((s:ℝ)^2)⁻¹))).trans (max_le (by simp) sc)
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left (2*s) aff

theorem kernel_contracts {s a j : ℕ} (pos : 0<s) (next : a<j) (within : j≤a+s^2) :
    |(profileKernel s a).eval (j:ℝ)|≤1/2 := by
  have sp : 0<(s:ℝ) := by exact_mod_cast pos
  have gap : 1≤(j:ℝ)-a := by
    have h : (a:ℝ)+1≤j := by exact_mod_cast next
    linarith
  have fit : (j:ℝ)-a≤(s:ℝ)^2 := by
    have h : (j:ℝ)≤a+(s:ℝ)^2 := by exact_mod_cast within
    linarith
  let y := 1-((j:ℝ)-a)*((s:ℝ)^2)⁻¹
  have mid : 0≤y := by dsimp [y];rw [←div_eq_mul_inv];have := (div_le_one (by positivity : 0<(s:ℝ)^2)).mpr fit;linarith
  have high : y≤1 := by dsimp [y];linarith [mul_nonneg (by linarith : 0≤(j:ℝ)-a) (inv_nonneg.mpr (sq_nonneg (s:ℝ)))]
  have gain : 1≤(1-y^2)*(s:ℝ)^2 := by
    have ey : (1-y)*(s:ℝ)^2=(j:ℝ)-a := by dsimp [y];field_simp;ring
    have mul := mul_nonneg (mul_nonneg mid (sub_nonneg.mpr high)) (sq_nonneg (s:ℝ))
    nlinarith
  have base := chebyshev_weight_bound (2*s) (by linarith : -1≤y) high
  have lim : ((U ℝ (2*s:ℕ)).eval y)^2≤(s:ℝ)^2 := by
    calc
      _ ≤ _*((1-y^2)*(s:ℝ)^2) := le_mul_of_one_le_right (sq_nonneg _) gain
      _ = (((U ℝ (2*s:ℕ)).eval y)^2*(1-y^2))*(s:ℝ)^2 := by ring
      _ ≤ 1*(s:ℝ)^2 := mul_le_mul_of_nonneg_right base (sq_nonneg _)
      _ = _ := one_mul _
  have bound : |(U ℝ (2*s:ℕ)).eval y|≤(s:ℝ) := by
    nlinarith [sq_abs ((U ℝ (2*s:ℕ)).eval y),abs_nonneg ((U ℝ (2*s:ℕ)).eval y)]
  change |(profileKernel s a).eval (j:ℝ)|≤1/2
  simp only [profileKernel,eval_mul,eval_C,eval_comp,eval_sub,eval_one,eval_X,abs_mul]
  change |(2*(s:ℝ)+1)⁻¹| * |(U ℝ (2*s:ℕ)).eval y|≤1/2
  rw [abs_of_pos (by positivity),←div_eq_inv_mul]
  apply (div_le_iff₀ (by positivity)).mpr
  linarith

end Erdos478.ProfileRecovery

#print axioms Erdos478.ProfileRecovery.chebyshev_weight_bound
#print axioms Erdos478.ProfileRecovery.profileKernel
#print axioms Erdos478.ProfileRecovery.kernel_value
#print axioms Erdos478.ProfileRecovery.kernel_degree
#print axioms Erdos478.ProfileRecovery.kernel_contracts
