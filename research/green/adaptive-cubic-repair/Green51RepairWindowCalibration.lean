import Green51SparseTraceMomentBounds

/-! # Dyadic sampling at logarithmic expected omission counts -/

open scoped Pointwise

open Finset Filter
open scoped Topology

namespace Green51AdaptiveShearRepair

theorem dyadic_crossing {M A : ℝ} {B : ℕ} (pos : 0≤M) (box : M/(2:ℝ)^B≤A) (large : A≤M) :
    ∃ n≤B,A/2≤M/(2:ℝ)^n ∧ M/(2:ℝ)^n≤A := by
  classical
  have ex : ∃ n : ℕ,M/(2:ℝ)^n≤A := ⟨B,box⟩
  let n := Nat.find ex
  have high : M/(2:ℝ)^n≤A := Nat.find_spec ex
  refine ⟨n,Nat.find_min' ex box,?_,high⟩
  by_cases zero : n=0
  · rw [zero,pow_zero,div_one] at high ⊢
    linarith
  · have low := lt_of_not_ge (Nat.find_min ex (show n-1<n by omega))
    have eq : (2:ℝ)^n=(2:ℝ)^(n-1)*2 := by rw [←pow_succ,show n-1+1=n by omega]
    rw [eq,←div_div]
    linarith

theorem small_exponential {ε μ : ℝ} (pos : 0<ε) (cap : μ≤-(Real.log ε)/2) :
    ε*Real.exp μ≤Real.sqrt ε := by
  have expo : Real.exp (μ+μ)≤ε⁻¹ := by
    calc
      _ ≤ Real.exp (-(Real.log ε)) := Real.exp_le_exp.mpr (by linarith)
      _ = ε⁻¹ := by rw [Real.exp_neg,Real.exp_log pos]
  have squared : (ε*Real.exp μ)^2≤ε := by
    rw [Real.exp_add] at expo
    have bd := mul_le_mul_of_nonneg_left expo (sq_nonneg ε)
    have eq : ε^2*ε⁻¹=ε := by field_simp
    nlinarith [bd.trans_eq eq]
  have root := Real.sq_sqrt pos.le
  nlinarith [Real.sqrt_nonneg ε,sq_nonneg (ε*Real.exp μ-Real.sqrt ε)]

end Green51AdaptiveShearRepair

#print axioms Green51AdaptiveShearRepair.dyadic_crossing
#print axioms Green51AdaptiveShearRepair.small_exponential
