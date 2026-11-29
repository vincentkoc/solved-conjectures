import Green53WalshFiniteCharacters
import Green53WalshZeroFibre

/-! # The exact characteristic expansion on zero-sum subsets -/

open scoped Pointwise

namespace Green53WalshSyndromeCounts
open Finset
open scoped Classical
variable {J : Type*} [Fintype J]

noncomputable def phaseCoeff (A T : Finset (V J)) (t : V J → ℝ) : ℂ :=
  (∏ r∈T,Complex.I*(Real.sin (t r):ℂ))*(∏ r∈A \ T,(Real.cos (t r):ℂ))

noncomputable def phaseSum (A : Finset (V J)) (t : V J → ℝ) : ℂ :=
  ∑ T∈subsets A 0,phaseCoeff A T t

theorem phase_expansion (A : Finset (V J)) (t : V J → ℝ) (x : V J) :
    Complex.exp (Complex.I* ∑ r∈A,(t r:ℂ)*character r x) =
      ∑ T∈A.powerset,phaseCoeff A T t*character (∑ r∈T,r) x := by
  classical
  rw [mul_sum,Complex.exp_sum]
  simp_rw [←mul_assoc,signed_phase]
  rw [prod_add]
  apply sum_congr rfl
  intro T _
  rw [prod_mul_distrib,product_character]
  unfold phaseCoeff
  ring

theorem phase_average (A : Finset (V J)) (t : V J → ℝ) :
    (∑ x : V J,Complex.exp (Complex.I*∑ r∈A,(t r:ℂ)*character r x)) =
      (2:ℂ)^Fintype.card J*phaseSum A t := by
  classical
  simp_rw [phase_expansion]
  rw [sum_comm]
  simp_rw [←mul_sum,sum_character]
  unfold phaseSum subsets
  rw [sum_filter,mul_sum]
  apply sum_congr rfl
  intro T _
  split_ifs <;> ring

theorem coefficient_bound (A T : Finset (V J)) (t : V J → ℝ) (sub : T⊆A) (w : ℝ)
    (bound : ∀ r∈A, |Real.sin (t r)|≤w) : ‖phaseCoeff A T t‖ ≤ w^T.card := by
  classical
  simp only [phaseCoeff,norm_mul,norm_prod,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs]
  have cs : (∏ r∈A \ T, |Real.cos (t r)|) ≤ 1 := by
    exact prod_le_one (fun _ _ => abs_nonneg _) (fun _ _ => Real.abs_cos_le_one _)
  calc
    _ ≤ (∏ r∈T,|Real.sin (t r)|)*1 := mul_le_mul_of_nonneg_left cs (prod_nonneg fun _ _ => abs_nonneg _)
    _ ≤ ∏ _r∈T,w := by
      rw [mul_one]
      exact prod_le_prod (fun _ _ => abs_nonneg _) (fun r hr => bound r (sub hr))
    _ = _ := by simp

theorem independent_error (A : Finset (V J)) (t : V J → ℝ) {w : ℝ}
    (bound : ∀ r∈A, |Real.sin (t r)|≤w) :
    ‖phaseSum A t - ∏ r∈A,(Real.cos (t r):ℂ)‖ ≤ mass A 0 w - 1 := by
  classical
  have he : (∅ : Finset (V J))∈subsets A 0 := by simp [subsets]
  have whole := sum_erase_add (subsets A 0) (fun T => phaseCoeff A T t) he
  have size := sum_erase_add (subsets A 0) (fun T => w^T.card) he
  change _ + _ = phaseSum A t at whole
  change _ + _ = mass A 0 w at size
  simp only [phaseCoeff,prod_empty,sdiff_empty,one_mul] at whole
  simp only [card_empty,pow_zero] at size
  rw [←whole,add_sub_cancel_right,←size,add_sub_cancel_right]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro T ht
  exact coefficient_bound A T t (mem_powerset.mp (mem_filter.mp (mem_erase.mp ht).2).1) w bound
end Green53WalshSyndromeCounts

#print axioms Green53WalshSyndromeCounts.phaseCoeff
#print axioms Green53WalshSyndromeCounts.phaseSum
#print axioms Green53WalshSyndromeCounts.phase_expansion
#print axioms Green53WalshSyndromeCounts.phase_average
#print axioms Green53WalshSyndromeCounts.coefficient_bound
#print axioms Green53WalshSyndromeCounts.independent_error
