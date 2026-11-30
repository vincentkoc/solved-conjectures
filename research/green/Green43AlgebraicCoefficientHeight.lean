import Green43AlgebraicPrimeCharges

/-! # Uniform evaluation height for integer polynomials allowed to vary with the interval -/

namespace Green43AlgebraicCoefficientHeight

open Finset Polynomial Real

theorem eval_height {N d h : ℕ} (hN : d+1 ≤ N) (F : ℤ[X]) (degree : F.natDegree ≤ d)
    (coeff : ∀ i ≤ d, (F.coeff i).natAbs ≤ N^h) {n : ℤ} (hn : n ∈ Icc (1 : ℤ) N) :
    (F.eval n).natAbs ≤ N^(h+d+1) := by
  obtain ⟨hn1,hnN⟩ := mem_Icc.mp hn
  have nn : n.natAbs ≤ N := by
    have : (n.natAbs : ℤ) = n := Int.natAbs_of_nonneg (by omega)
    exact_mod_cast (this.trans_le hnN)
  have np : 1 ≤ N := by omega
  rw [eval_eq_sum_range]
  apply le_trans (Int.natAbs_sum_le _ _)
  calc
    _ ≤ ∑ _i ∈ range (F.natDegree+1), N^h*N^d := by
      apply sum_le_sum
      intro i hi
      have id : i ≤ d := by have := mem_range.mp hi; omega
      rw [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.mul_le_mul (coeff i id) ((Nat.pow_le_pow_left nn _).trans (Nat.pow_le_pow_right np id))
    _ = (F.natDegree+1) * (N^h*N^d) := by simp
    _ ≤ N * (N^h*N^d) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by rw [pow_succ, pow_add]; ring

theorem log_height {N d h : ℕ} (hN : d+1 ≤ N) (F : ℤ[X]) (degree : F.natDegree ≤ d)
    (coeff : ∀ i ≤ d, (F.coeff i).natAbs ≤ N^h) {n : ℤ} (hn : n ∈ Icc (1 : ℤ) N)
    (nonroot : F.eval n ≠ 0) :
    log (F.eval n).natAbs ≤ ((h+d+1 : ℕ) : ℝ)*log N := by
  rw [← log_pow]
  apply log_le_log (by exact_mod_cast Int.natAbs_pos.mpr nonroot)
  exact_mod_cast eval_height hN F degree coeff hn

end Green43AlgebraicCoefficientHeight

#print axioms Green43AlgebraicCoefficientHeight.eval_height
#print axioms Green43AlgebraicCoefficientHeight.log_height
