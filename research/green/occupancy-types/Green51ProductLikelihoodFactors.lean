import Green51ProductTypeFrequencies
import Green51BinomialTypeLikelihood

/-! # Factoring the empirical likelihood over column sizes -/

open scoped Pointwise

open Finset Real
namespace Green51OccupancyTypes
open scoped Classical
variable {a b : ℕ} (m : Fin (a+1) → ℕ)

theorem proportion_apply (j : Fin (a+1)) :
    proportions m b j=(m j:ℝ)/b := by simp [proportions,extended_counts,j.isLt]

theorem weighted_failures (total : (∑ j,m j)=b) (weight : (∑ j,m j*j.val)=b) :
    (∑ j,m j*(a-j.val))=a*b-b := by
  have eq (j : Fin (a+1)) : m j*(a-j.val)+m j*j.val=m j*a := by
    rw [←Nat.mul_add,Nat.sub_add_cancel (Nat.le_of_lt_succ j.isLt)]
  have key : (∑ j,m j*(a-j.val))+(∑ j,m j*j.val)=(∑ j,m j)*a := by
    rw [←sum_add_distrib,sum_mul];exact sum_congr rfl (fun j _ => eq j)
  rw [total,weight,Nat.mul_comm b a] at key
  omega

theorem binomial_product (total : (∑ j,m j)=b) (weight : (∑ j,m j*j.val)=b) (p q : ℝ) :
    (∏ j:Fin (a+1),(binomial_atom a j p q)^m j)=
      (∏ j:Fin (a+1),(a.choose j.val:ℝ)^m j)*(p^b*q^(a*b-b)) := by
  simp only [binomial_atom,mul_pow,←pow_mul,prod_mul_distrib,prod_pow_eq_pow_sum]
  rw [show (∑ j:Fin (a+1),j.val*m j)=b by simpa only [Nat.mul_comm] using weight,
    show (∑ j:Fin (a+1),(a-j.val)*m j)=a*b-b by simpa only [Nat.mul_comm] using weighted_failures m total weight]

theorem tilted_product (bp : 0<b) {p q : ℝ} (pp : 0<p) (qp : 0<q) :
    (∏ j:Fin (a+1),(binomial_atom a j p q)^m j)*exp (b*divergence a p q (proportions m b))=
      ∏ j:Fin (a+1),((m j:ℝ)/b)^m j := by
  have bc : (0:ℝ)<b := by exact_mod_cast bp
  unfold divergence
  rw [←Fin.sum_univ_eq_sum_range,mul_sum,exp_sum,←prod_mul_distrib]
  apply prod_congr rfl
  intro j hj
  rw [←mul_assoc,proportion_apply,show (b:ℝ)*((m j:ℝ)/b)=m j by field_simp,exp_nat_mul]
  by_cases z : m j=0
  · simp [z]
  · have mc : (0:ℝ)< m j := by exact_mod_cast Nat.pos_of_ne_zero z
    have pos := atom_positive pp qp (Nat.le_of_lt_succ j.isLt)
    have ratio : 0<likelihood a p q (proportions m b) j := by
      rw [likelihood,proportion_apply];exact div_pos (div_pos mc bc) pos
    rw [exp_log ratio,←mul_pow,likelihood,proportion_apply]
    congr 1
    field_simp

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.proportion_apply
#print axioms Green51OccupancyTypes.weighted_failures
#print axioms Green51OccupancyTypes.binomial_product
#print axioms Green51OccupancyTypes.tilted_product
