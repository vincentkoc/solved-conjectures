import Mathlib

/-! Truncated coefficient mass for perturbations of the monomial basis. -/

open Finset Polynomial

namespace AtiyahSutcliffe.Cone

noncomputable def mass (n : ℕ) (P : ℂ[X]) : ℝ := ∑ k ∈ range n, ‖P.coeff k‖

theorem mass_nonneg (n : ℕ) (P : ℂ[X]) : 0 ≤ mass n P := sum_nonneg fun _ _ => norm_nonneg _

theorem mass_add (n : ℕ) (P Q : ℂ[X]) : mass n (P+Q) ≤ mass n P + mass n Q := by
  simp only [mass,coeff_add,← sum_add_distrib]
  exact sum_le_sum fun _ _ => norm_add_le ..

theorem mass_scale (n : ℕ) (a : ℂ) (P : ℂ[X]) : mass n (C a * P) = ‖a‖*mass n P := by
  simp [mass, coeff_C_mul, mul_sum]

theorem mass_shift (n d : ℕ) (P : ℂ[X]) : mass n (P*X^d) ≤ mass n P := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ, ← mul_assoc]
    apply le_trans _ ih
    cases n with
    | zero => simp [mass]
    | succ n =>
      let Q := P*X^d
      change mass (n+1) (Q*X) ≤ mass (n+1) Q
      unfold mass
      conv_lhs => rw [Finset.sum_range_succ']
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [coeff_mul_X, coeff_mul_X_zero, norm_zero, add_zero]
      exact le_add_of_nonneg_right (norm_nonneg _)

theorem mass_power_le (n d : ℕ) : mass n (X^d) ≤ 1 := by
  calc
    _ ≤ mass n (1 : ℂ[X]) := by simpa using mass_shift n d (1 : ℂ[X])
    _ ≤ 1 := by cases n <;> simp [mass, coeff_one, apply_ite norm]

theorem mass_sum {ι : Type*} (n : ℕ) (S : Finset ι) (P : ι → ℂ[X]) :
    mass n (∑ i ∈ S, P i) ≤ ∑ i ∈ S, mass n (P i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [mass]
  | @insert i S hi ih =>
    simp only [sum_insert hi]
    exact (mass_add ..).trans (add_le_add_right ih _)

private theorem mass_basis (n : ℕ) (c : Fin n → ℂ) :
    mass n (∑ i : Fin n, C (c i) * X^(i:ℕ)) = ∑ i, ‖c i‖ := by
  unfold mass
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro k _
  congr 1
  rw [finsetSum_coeff]
  simp [coeff_C_mul, coeff_X_pow, ← Fin.ext_iff, mul_ite]

theorem independent_of_mass {n : ℕ} (P : Fin n → ℂ[X])
    (he : ∀ i, mass n (P i-X^(i:ℕ)) < 1) : LinearIndependent ℂ P := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c rel i
  by_contra nonzero
  have hrel : ∑ j, C (c j) * P j = 0 := by simpa [smul_eq_C_mul] using rel
  have trans : (∑ j, C (c j) * X^(j:ℕ)) = ∑ j, C (-c j) * (P j-X^(j:ℕ)) := by
    simp_rw [map_neg, neg_mul, mul_sub]
    rw [sum_neg_distrib, sum_sub_distrib, hrel, zero_sub, neg_neg]
  have b := mass_sum n univ (fun j : Fin n => C (-c j) * (P j-X^(j:ℕ)))
  rw [← trans, mass_basis] at b
  simp only [mass_scale, norm_neg] at b
  have strict : (∑ j, ‖c j‖ * mass n (P j-X^(j:ℕ))) < ∑ j, ‖c j‖ := by
    have weak (j : Fin n) : ‖c j‖ * mass n (P j-X^(j:ℕ)) ≤ ‖c j‖ := by
      simpa using mul_le_mul_of_nonneg_left (he j).le (norm_nonneg (c j))
    have strong : ‖c i‖ * mass n (P i-X^(i:ℕ)) < ‖c i‖ := by
      simpa using mul_lt_mul_of_pos_left (he i) (norm_pos_iff.mpr nonzero)
    exact sum_lt_sum (fun j _ => weak j) ⟨i, mem_univ _, strong⟩
  exact (not_lt_of_ge b) strict

#print axioms AtiyahSutcliffe.Cone.mass_shift
#print axioms AtiyahSutcliffe.Cone.independent_of_mass

end AtiyahSutcliffe.Cone
