import RefactorablePrimeFactorWeight
import Mathlib.NumberTheory.Chebyshev

/-! Removing a prime power from a square-refactorable root. -/
namespace RefactorableNumber.SquareRootCount
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

def residual (m : ℕ) : Prop := (simpleFactors m).card ≤ 2*m.factorization 3+1

noncomputable def residualWeight : ArithmeticFunction ℝ :=
  by classical exact ⟨fun n => if n≠0 ∧ residual n then 1 else 0,by simp⟩

noncomputable def lambdaThree : ArithmeticFunction ℝ :=
  ⟨fun n => if 3∣n then vonMangoldt n else 0,by simp⟩

theorem residual_nonneg (m : ℕ) : 0 ≤ residualWeight m := by
  classical
  change 0 ≤ if m≠0 ∧ residual m then (1:ℝ) else 0
  split <;> norm_num

theorem lambdaThree_nonneg (d : ℕ) : 0 ≤ lambdaThree d := by
  change 0 ≤ if 3∣d then vonMangoldt d else 0
  split
  · exact vonMangoldt_nonneg
  · rfl

theorem residual_of_removal {m d : ℕ} (root : ((m*d)^2).IsRefactorable) (hm : 0 < m)
    (power : IsPrimePow d) (cop : ¬3∣d) : residual m := by
  have div := simple_factor_budget root
  obtain ⟨p,j,pr,_,rfl⟩ := (isPrimePow_nat_iff d).mp power
  have rem := prime_power_removal (j:=j) hm pr
  rw [Nat.factorization_mul hm.ne' (pow_ne_zero j pr.ne_zero),Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd cop,add_zero] at div
  unfold residual
  omega

theorem residual_log_point {a : ℕ} (root : (a^2).IsRefactorable) (ha : 0 < a) :
    Real.log a ≤ (residualWeight*vonMangoldt) a+(lambdaThree*(ζ : ArithmeticFunction ℕ)) a := by
  rw [← vonMangoldt_sum,ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal' (fun m d => residualWeight m * vonMangoldt d),
    coe_mul_zeta_apply,← sum_add_distrib]
  apply sum_le_sum
  intro d hd
  by_cases zero : vonMangoldt d=0
  · simpa only [zero,mul_zero,zero_add] using (show 0 ≤ lambdaThree d from lambdaThree_nonneg d)
  by_cases hit : 3∣d
  · have eq : lambdaThree d=vonMangoldt d := by simp [lambdaThree,hit]
    rw [eq]
    linarith [mul_nonneg (residual_nonneg (a/d)) (vonMangoldt_nonneg (n:=d))]
  · have dv := Nat.dvd_of_mem_divisors hd
    have hm := Nat.div_pos (Nat.le_of_dvd ha dv) (Nat.pos_of_dvd_of_pos dv ha)
    have res := residual_of_removal (m:=a/d) (d:=d) (by rwa [Nat.div_mul_cancel dv]) hm
      (vonMangoldt_ne_zero_iff.mp zero) hit
    have eq : residualWeight (a/d)=1 := by simp [residualWeight,hm.ne',res]
    rw [eq,one_mul]
    exact le_add_of_nonneg_right (lambdaThree_nonneg _)

#print axioms RefactorableNumber.SquareRootCount.residual_of_removal
#print axioms RefactorableNumber.SquareRootCount.residual_log_point
end RefactorableNumber.SquareRootCount
