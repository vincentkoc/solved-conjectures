import RefactorableResidualConvolution
import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-! The prime-power contribution at three has bounded reciprocal sum. -/
namespace RefactorableNumber.SquareRootCount
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta

theorem lambdaThree_support {n : ℕ} (nz : lambdaThree n≠0) :
    ∃ j : ℕ, j ≤ n ∧ n=3^j := by
  have div : 3∣n := by
    by_contra h
    exact nz (by simp [lambdaThree,h])
  have eq : lambdaThree n=vonMangoldt n := by simp [lambdaThree,div]
  rw [eq] at nz
  obtain ⟨p,j,pr,jp,rfl⟩ := (isPrimePow_nat_iff n).mp (vonMangoldt_ne_zero_iff.mp nz)
  have pe := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pr).mp (Nat.prime_three.dvd_of_dvd_pow div)
  subst p
  refine ⟨j,?_,rfl⟩
  have lt := Nat.factorization_lt 3 (pow_ne_zero j (by decide : (3:ℕ)≠0))
  simpa [Nat.factorization_pow,Nat.prime_three.factorization] using lt.le

theorem lambdaThree_reciprocal (Y : ℕ) :
    (∑ n ∈ Ioc 0 Y,lambdaThree n/n) ≤ 2*Real.log 3 := by
  classical
  let S := (Ioc 0 Y).filter fun n => lambdaThree n≠0
  let T := (range (Y+1)).image fun j => (3:ℕ)^j
  have sub : S ⊆ T := by
    intro n hn
    obtain ⟨rng,nz⟩ := mem_filter.mp hn
    obtain ⟨j,le,eq⟩ := lambdaThree_support nz
    exact mem_image.mpr ⟨j,mem_range.mpr (by have z := (mem_Ioc.mp rng).2; omega),eq.symm⟩
  have each (j : ℕ) : lambdaThree (3^j) ≤ Real.log 3 := by
    by_cases h : j=0
    · simp [h,lambdaThree,Real.log_nonneg (by norm_num : 1 ≤ (3:ℝ))]
    · have D := dvd_pow_self (3:ℕ) h
      simp [lambdaThree,D,vonMangoldt_apply_pow h,vonMangoldt_apply_prime Nat.prime_three]
  calc
    _ = ∑ n ∈ S,lambdaThree n/n := by
      rw [show S=(Ioc 0 Y).filter _ from rfl,sum_filter]
      apply sum_congr rfl
      intro n _
      by_cases h : lambdaThree n=0 <;> simp [h]
    _ ≤ ∑ n ∈ T,lambdaThree n/n := sum_le_sum_of_subset_of_nonneg sub (fun n _ _ =>
      div_nonneg (lambdaThree_nonneg _) (Nat.cast_nonneg _))
    _ = ∑ j ∈ range (Y+1),lambdaThree (3^j)/(3:ℝ)^j := by
      rw [show T=(range (Y+1)).image (fun j => (3:ℕ)^j) from rfl,
        sum_image (fun _ _ _ _ eq => (pow_right_strictMono₀ (by decide : 1 < (3:ℕ))).injective eq)]
      push_cast
      rfl
    _ ≤ ∑ j ∈ range (Y+1),Real.log 3*((3:ℝ)⁻¹)^j := by
      apply sum_le_sum
      intro j _
      simpa only [div_eq_mul_inv,inv_pow] using div_le_div_of_nonneg_right (each j) (show 0 ≤ (3:ℝ)^j by positivity)
    _ ≤ _ := by
      rw [← mul_sum,mul_comm (2:ℝ)]
      apply mul_le_mul_of_nonneg_left _ (Real.log_nonneg (by norm_num))
      have h := (summable_geometric_of_lt_one (by norm_num : 0 ≤ (3:ℝ)⁻¹) (by norm_num)).sum_le_tsum
        (range (Y+1)) (fun _ _ => by positivity)
      rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
      norm_num at h ⊢
      linarith

theorem lambdaThree_total (Y : ℕ) :
    (∑ n ∈ Ioc 0 Y,(lambdaThree*(ζ : ArithmeticFunction ℕ)) n) ≤ Y*(2*Real.log 3) := by
  rw [sum_Ioc_mul_eq_sum_sum]
  calc
    _ ≤ ∑ m ∈ Ioc 0 Y, (Y:ℝ)*(lambdaThree m/m) := by
      apply sum_le_sum
      intro m hm
      have zeta (M : ℕ) : (∑ n ∈ Ioc 0 M,(ζ n:ℝ)) = M := by exact_mod_cast sum_Ioc_zeta M
      simp only [ArithmeticFunction.natCoe_apply,zeta]
      have h := Nat.cast_div_le (α:=ℝ) (m:=Y) (n:=m)
      calc
        _ ≤ lambdaThree m*((Y:ℝ)/m) := mul_le_mul_of_nonneg_left h (lambdaThree_nonneg m)
        _ = _ := by ring
    _ ≤ _ := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left (lambdaThree_reciprocal Y) (Nat.cast_nonneg _)

#print axioms RefactorableNumber.SquareRootCount.lambdaThree_reciprocal
#print axioms RefactorableNumber.SquareRootCount.lambdaThree_total
end RefactorableNumber.SquareRootCount
