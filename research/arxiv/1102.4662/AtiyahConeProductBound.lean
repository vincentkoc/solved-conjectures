import AtiyahConeCoefficientMass

/-! A product bound for perturbations of linear factors of monomials. -/

open Finset Polynomial

namespace AtiyahSutcliffe.Cone

theorem mass_product {ι : Type*} (n : ℕ) (S : Finset ι) (e f : ι → ℕ) (u : ι → ℂ) :
    mass n ((∏ j ∈ S, (X^(e j) + C (u j)*X^(f j))) - X^(∑ j ∈ S, e j)) ≤
      (∏ j ∈ S, (1+‖u j‖)) - 1 := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert j S hj ih =>
    let P : ℂ[X] := ∏ k ∈ S, (X^(e k) + C (u k)*X^(f k))
    let d := ∑ k ∈ S, e k
    let B := ∏ k ∈ S, (1+‖u k‖)
    change mass n (P-X^d) ≤ B-1 at ih
    simp only [prod_insert hj, sum_insert hj, pow_add]
    change mass n ((X^e j+C (u j)*X^f j)*P-X^e j*X^d) ≤ (1+‖u j‖)*B-1
    have hP : mass n P ≤ B := by
      have h := mass_add n (P-X^d) (X^d)
      rw [sub_add_cancel] at h
      linarith [mass_power_le n d]
    have hsplit : (X^e j+C (u j)*X^f j)*P-X^e j*X^d =
        (P-X^d)*X^e j + C (u j)*(P*X^f j) := by ring
    rw [hsplit]
    calc
      _ ≤ mass n ((P-X^d)*X^e j) + mass n (C (u j)*(P*X^f j)) := mass_add ..
      _ ≤ (B-1) + ‖u j‖*B := by
        rw [mass_scale]
        exact add_le_add ((mass_shift ..).trans ih)
          (mul_le_mul_of_nonneg_left ((mass_shift ..).trans hP) (norm_nonneg _))
      _ = _ := by ring

#print axioms AtiyahSutcliffe.Cone.mass_product

end AtiyahSutcliffe.Cone
