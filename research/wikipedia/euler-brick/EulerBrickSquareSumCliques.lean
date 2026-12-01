import EulerBrickCharacterCorrelation

/-! A second-moment bound for sets with square restricted sums in a finite field. -/

open Finset
namespace EulerBrick.Height
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

private theorem translate_energy (odd : ringChar F ≠ 2) (A : Finset F) :
    ∑ x : F, (∑ a ∈ A, quadraticChar F (x+a))^2 =
      (A.card:ℤ)*((Fintype.card F:ℤ)-A.card) := by
  classical
  calc ∑ x : F, (∑ a ∈ A, quadraticChar F (x+a))^2 =
      ∑ a ∈ A, ∑ b ∈ A, ∑ x : F, quadraticChar F (x+a)*quadraticChar F (x+b) := by
        simp_rw [sq,sum_mul,mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro a _
        rw [sum_comm]
    _ = ∑ a ∈ A, ∑ b ∈ A, ((if a=b then (Fintype.card F:ℤ) else 0)-1) := by
        apply sum_congr rfl
        intro a _
        apply sum_congr rfl
        intro b _
        rw [shifted_correlation odd]
        split <;> simp_all
    _ = _ := by
        simp [sum_sub_distrib,Finset.sum_ite_eq,mul_sub]

/-- A clique of restricted square sums has at most three plus the square root of the field size. -/
theorem square_sum_clique (odd : ringChar F ≠ 2) (A : Finset F)
    (pairs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → IsSquare (x+y)) (size : 3 ≤ A.card) :
    ((A.card:ℤ)-3)^2 + A.card ≤ Fintype.card F := by
  classical
  let row (x : F) := ∑ y ∈ A, quadraticChar F (x+y)
  have lower (x : F) (hx : x ∈ A) : (A.card:ℤ)-3 ≤ row x := by
    have h (y : F) (hy : y ∈ A) : 1-(if y=x then 2 else 0)-(if y= -x then 1 else 0) ≤
        quadraticChar F (x+y) := by
      by_cases zero : x+y=0
      · have yr : y= -x := eq_neg_of_add_eq_zero_left (add_comm x y ▸ zero)
        simp [yr]
        split <;> norm_num
      by_cases eq : y=x
      · have bd := quadraticChar_sq_one zero
        simp [eq] at bd ⊢
        split <;> rcases bd with h | h <;> omega
      · rw [if_neg eq,quadraticChar_one_iff_isSquare zero |>.mpr (pairs x hx y hy (Ne.symm eq))]
        by_cases neg : y= -x <;> simp [neg]
    have bound := sum_le_sum h
    have neg : (if -x ∈ A then (1:ℤ) else 0) ≤ 1 := by split <;> norm_num
    simp [sum_sub_distrib,Finset.sum_ite_eq',hx] at bound
    dsimp [row]
    split at neg <;> simp_all <;> omega
  have nn : (0:ℤ) ≤ A.card-3 := by omega
  have lift := calc
    (A.card:ℤ)*((A.card:ℤ)-3)^2 = ∑ _ ∈ A, ((A.card:ℤ)-3)^2 := by simp
    _ ≤ ∑ x ∈ A, (row x)^2 := sum_le_sum fun x hx => pow_le_pow_left₀ nn (lower x hx) 2
    _ ≤ ∑ x : F, (row x)^2 := sum_le_sum_of_subset_of_nonneg (subset_univ A) (fun _ _ _ => sq_nonneg _)
    _ = _ := translate_energy odd A
  have apos : (0:ℤ) < A.card := by exact_mod_cast (show 0<A.card by omega)
  have h := (mul_le_mul_iff_right₀ apos).mp lift
  linarith

#print axioms EulerBrick.Height.square_sum_clique
end EulerBrick.Height
