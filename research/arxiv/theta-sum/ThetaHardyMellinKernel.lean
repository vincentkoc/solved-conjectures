import ThetaHardyProfileMajorants
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! Complex Mellin differences gain one power uniformly on bounded vertical strips. -/
noncomputable section
open Filter Topology Real Complex
namespace Arxiv.«2501.03234».ThetaHardyMellinKernel

def frequency (n : ℕ) : ℝ := (n:ℝ)+1
def mode (n : ℕ) (z : ℂ) := Complex.exp (-z*(Real.log (frequency n):ℂ))
def kernel (n : ℕ) (z : ℂ) := mode n z-mode (n+1) z

lemma pos (n : ℕ) : 0 < frequency n := by unfold frequency;positivity
lemma one_le (n : ℕ) : 1 ≤ frequency n := by unfold frequency;linarith only [Nat.cast_nonneg (α:=ℝ) n]
lemma succ (n : ℕ) : frequency (n+1)=frequency n+1 := by simp [frequency]
lemma norm_mode (n : ℕ) (z : ℂ) : ‖mode n z‖=frequency n^(-z.re) := by
  rw [mode,Complex.norm_exp,Real.rpow_def_of_pos (pos _)]
  congr 1
  simp [Complex.mul_re,mul_comm]

lemma exp_diff {B : ℝ} {w : ℂ} (h : ‖w‖ ≤ B) : ‖Complex.exp w-1‖ ≤ (Real.exp B+2)*‖w‖ := by
  by_cases h₁ : ‖w‖ ≤ 1
  · apply (Complex.norm_exp_sub_one_le h₁).trans
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.exp_pos B]) (norm_nonneg _)
  · have b := (norm_sub_le (Complex.exp w) 1).trans (add_le_add ((Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr h)) le_rfl)
    rw [norm_one] at b
    exact b.trans ((by linarith : Real.exp B+1 ≤ Real.exp B+2).trans
      (le_mul_of_one_le_right (by positivity : 0 ≤ Real.exp B+2) (le_of_not_ge h₁)))

theorem estimate {a B : ℝ} {z : ℂ} (ha : a ≤ z.re) (hB : ‖z‖ ≤ B) (n : ℕ) :
    ‖kernel n z‖ ≤ ((Real.exp B+2)*B)*frequency n^(-1-a) := by
  let x := frequency n
  have xp : 0 < x := pos n
  have x1 : 1 ≤ x := one_le n
  let t := Real.log (1+1/x)
  have t0 : 0 ≤ t := Real.log_nonneg (by linarith only [one_div_pos.mpr xp] : 1 ≤ 1+1/x)
  have tb : t ≤ 1/x := (Real.log_le_sub_one_of_pos (by positivity : 0 < 1+1/x)).trans_eq (by ring)
  have t1 : t ≤ 1 := tb.trans ((div_le_one xp).mpr x1)
  have ld : Real.log (frequency (n+1))=Real.log x+t := by
    rw [succ,show frequency n+1=x*(1+1/x) by change x+1=x*(1+1/x);field_simp,Real.log_mul xp.ne' (by positivity : (1+1/x:ℝ)≠0)]
  let w := -z*(t:ℂ)
  have size : ‖w‖=‖z‖*t := by simp [w,Real.norm_eq_abs,abs_of_nonneg t0]
  have wm : ‖w‖ ≤ B := by rw [size];exact (mul_le_of_le_one_right (norm_nonneg _) t1).trans hB
  have wb : ‖w‖ ≤ B/x := by
    rw [size,div_eq_mul_one_div]
    exact mul_le_mul hB tb t0 ((norm_nonneg _).trans hB)
  have shift : mode (n+1) z=mode n z*Complex.exp w := by
    unfold mode
    rw [ld,Complex.ofReal_add,mul_add,Complex.exp_add]
  rw [kernel,shift,←mul_one_sub, norm_mul,norm_sub_rev 1 (Complex.exp w),norm_mode]
  have base := Real.rpow_le_rpow_of_exponent_le x1 (neg_le_neg ha)
  have f := (exp_diff wm).trans (mul_le_mul_of_nonneg_left wb (by positivity : 0 ≤ Real.exp B+2))
  apply (mul_le_mul base f (norm_nonneg _) (Real.rpow_nonneg xp.le _)).trans_eq
  rw [show -1-a=(-a)+(-1) by ring,Real.rpow_add xp,Real.rpow_neg_one]
  change x^(-a)*((Real.exp B+2)*(B/x))=(Real.exp B+2)*B*(x^(-a)*x⁻¹)
  ring

lemma holomorphic (n : ℕ) : Differentiable ℂ (kernel n) := by unfold kernel mode;fun_prop

#print axioms estimate
#print axioms holomorphic
end Arxiv.«2501.03234».ThetaHardyMellinKernel
