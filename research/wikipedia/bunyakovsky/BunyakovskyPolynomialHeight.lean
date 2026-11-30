import BunyakovskyPolynomialResidues

/-! # An explicit height bound for polynomial values -/

open Finset Polynomial

namespace Bunyakovsky.AlmostPrimeValues

private theorem sum_abs_bound {ι : Type*} (s : Finset ι) (a : ι → ℤ) :
    (∑ i ∈ s, a i).natAbs ≤ ∑ i ∈ s, (a i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (Int.natAbs_add_le ..).trans (Nat.add_le_add_left ih _)

/-- The coefficient height in this bound is independent of the parameter. -/
theorem evaluation_bound (f : ℤ[X]) (n : ℕ) (hn : 0 < n) :
    (f.eval (n:ℤ)).natAbs ≤ (∑ i ∈ f.support, (f.coeff i).natAbs)*n^f.natDegree := by
  rw [eval_eq_sum,Polynomial.sum_def,Finset.sum_mul]
  apply (sum_abs_bound ..).trans
  apply sum_le_sum
  intro i hi
  rw [Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_natCast]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hn (le_natDegree_of_mem_supp i hi))

end Bunyakovsky.AlmostPrimeValues

#print axioms Bunyakovsky.AlmostPrimeValues.evaluation_bound
