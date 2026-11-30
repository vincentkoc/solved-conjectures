import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic

/-! An elementary finite-sample variance and an upper bound for the
fraction outside a symmetric interval. -/

namespace Erdos722.DenseRegularCollisions
open Finset
open scoped Classical
noncomputable section
variable {I : Type*} [Fintype I] [Nonempty I]

def finiteMean (f : I → ℝ) : ℝ := (∑ i, f i)/(Fintype.card I:ℝ)

theorem shifted_mean_square (f : I → ℝ) (a : ℝ) :
    finiteMean (fun i => (f i-a)^2) =
      finiteMean (fun i => f i^2) - 2*a*finiteMean f + a^2 := by
  have pos : (Fintype.card I:ℝ)≠0 := by exact_mod_cast Fintype.card_pos.ne'
  simp only [finiteMean, sub_sq, sum_add_distrib, sum_sub_distrib, ←sum_mul, ←mul_sum,
    sum_const, card_univ, nsmul_eq_mul]
  field_simp

theorem variance_identity (f : I → ℝ) :
    finiteMean (fun i => (f i-finiteMean f)^2) = finiteMean (fun i => f i^2) - (finiteMean f)^2 := by
  rw [shifted_mean_square]
  ring

theorem tail_from_deviations (f : I → ℝ) (a : ℝ) {η : ℝ} (positive : 0<η) :
    η^2 * (((univ.filter fun i : I => η≤|f i-a|).card:ℝ)/(Fintype.card I:ℝ)) ≤
      finiteMean (fun i => (f i-a)^2) := by
  let bad := univ.filter fun i : I => η≤|f i-a|
  have lower (i : I) (_ : i∈univ) : (if i∈bad then η^2 else 0) ≤ (f i-a)^2 := by
    split_ifs with yes
    · have val := sq_le_sq' (by linarith only [abs_nonneg (f i-a),positive] : -|f i-a|≤η)
        ((mem_filter.mp yes).2)
      simpa only [sq_abs] using val
    · exact sq_nonneg _
  have add := sum_le_sum lower
  rw [←sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul] at add
  change η^2*((bad.card:ℝ)/(Fintype.card I:ℝ)) ≤ (∑ i, (f i-a)^2)/(Fintype.card I:ℝ)
  rw [←mul_div_assoc, mul_comm (η^2)]
  exact div_le_div_of_nonneg_right add (by positivity)

#print axioms finiteMean
#print axioms shifted_mean_square
#print axioms variance_identity
#print axioms tail_from_deviations
end
end Erdos722.DenseRegularCollisions
