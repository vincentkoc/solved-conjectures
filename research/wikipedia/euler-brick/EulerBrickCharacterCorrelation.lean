import Mathlib

/-! Orthogonality of translates of the quadratic character, including the diagonal. -/

open Finset
namespace EulerBrick.Height
variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

theorem shifted_correlation (odd : ringChar F ≠ 2) (a b : F) :
    ∑ x : F, quadraticChar F (x+a)*quadraticChar F (x+b) =
      if a=b then (Fintype.card F:ℤ)-1 else -1 := by
  classical
  by_cases same : a=b
  · subst b
    rw [if_pos rfl]
    have point (x : F) : quadraticChar F (x+a)*quadraticChar F (x+a) =
        1-(if x = -a then 1 else 0 : ℤ) := by
      by_cases h : x = -a
      · simp [h]
      · rw [if_neg h,sub_zero,←sq,quadraticChar_sq_one]
        exact fun z => h (eq_neg_of_add_eq_zero_left z)
    simp_rw [point]
    simp
  rw [if_neg same]
  let f : F ≃ F := ((Equiv.addRight b).trans (Equiv.divLeft₀ (a-b) (sub_ne_zero.mpr same))).trans
    (Equiv.addLeft 1)
  have form (x : F) : f x = 1+(a-b)/(x+b) := rfl
  have point (x : F) : quadraticChar F (x+a)*quadraticChar F (x+b) =
      quadraticChar F (f x)-(if x = -b then 1 else 0 : ℤ) := by
    by_cases h : x = -b
    · simp [h,form]
    have ne : x+b ≠ 0 := fun z => h (eq_neg_of_add_eq_zero_left z)
    rw [if_neg h,sub_zero]
    have id : (x+a)*(x+b) = f x*(x+b)^2 := by rw [form]; field_simp; ring
    rw [←map_mul,id,map_mul,quadraticChar_sq_one' ne,mul_one]
  simp_rw [point]
  rw [sum_sub_distrib,Equiv.sum_comp f (quadraticChar F),quadraticChar_sum_zero odd]
  simp

#print axioms EulerBrick.Height.shifted_correlation
end EulerBrick.Height
