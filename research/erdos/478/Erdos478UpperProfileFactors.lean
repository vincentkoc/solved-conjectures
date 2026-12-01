import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic

/-! Annihilate every exceptional large support point without amplifying
the lower part of the support relative to its first point. -/
namespace Erdos478.ProfileRecovery
open Finset Polynomial

noncomputable def upperFactors (H : Finset ℕ) (a : ℕ) : ℝ[X] :=
  ∏ j∈H,C (((j:ℝ)-a)⁻¹)*(C (j:ℝ)-X)

theorem upper_value (H : Finset ℕ) (a : ℕ) (above : ∀ j∈H,a<j) : (upperFactors H a).eval (a:ℝ)=1 := by
  simp only [upperFactors,eval_prod,eval_mul,eval_C,eval_sub,eval_X]
  apply prod_eq_one
  intro j hj
  exact inv_mul_cancel₀ (sub_ne_zero.mpr (by exact_mod_cast (above j hj).ne'))

theorem upper_zero {H : Finset ℕ} {a j : ℕ} (hj : j∈H) : (upperFactors H a).eval (j:ℝ)=0 := by
  simp only [upperFactors,eval_prod,eval_mul,eval_C,eval_sub,eval_X]
  exact prod_eq_zero hj (by simp)

theorem upper_nonexpanding (H : Finset ℕ) {a i : ℕ} (lo : a ≤ i) (above : ∀ j∈H,i < j) :
    |(upperFactors H a).eval (i:ℝ)|≤1 := by
  simp only [upperFactors,eval_prod,eval_mul,eval_C,eval_sub,eval_X,abs_prod]
  apply prod_le_one (fun _ _ ↦ abs_nonneg _)
  intro j hj
  have jpos : (i:ℝ)<j := by exact_mod_cast above j hj
  have apos : (a:ℝ) ≤ i := by exact_mod_cast lo
  rw [←div_eq_inv_mul,abs_of_nonneg (div_nonneg (by linarith) (by linarith)),div_le_one (by linarith)]
  linarith

theorem upper_degree (H : Finset ℕ) (a : ℕ) : (upperFactors H a).natDegree≤H.card := by
  unfold upperFactors
  calc
    _ ≤ ∑ j∈H,(C (((j:ℝ)-a)⁻¹)*(C (j:ℝ)-X)).natDegree := natDegree_prod_le ..
    _ ≤ ∑ _j∈H,1 := by
      apply sum_le_sum
      intro j _
      exact (natDegree_C_mul_le _ _).trans ((natDegree_sub_le _ _).trans (max_le (by simp) (by simp)))
    _ = _ := by simp

end Erdos478.ProfileRecovery

#print axioms Erdos478.ProfileRecovery.upperFactors
#print axioms Erdos478.ProfileRecovery.upper_value
#print axioms Erdos478.ProfileRecovery.upper_zero
#print axioms Erdos478.ProfileRecovery.upper_nonexpanding
#print axioms Erdos478.ProfileRecovery.upper_degree
