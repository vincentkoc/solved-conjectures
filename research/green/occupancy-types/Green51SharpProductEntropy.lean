import Green51ProductTypeEnumeration
import Green51ProductLikelihoodFactors
import Green51EmpiricalMassPolynomial

/-! # Entropy bounds attained to polynomial accuracy on product subgroups -/

open scoped Pointwise

open Finset Real Green51ExactTilingMenus
namespace Green51OccupancyTypes
open scoped Classical Pointwise

theorem atom_le_one {n j : ℕ} (fit : j≤n) {p q : ℝ} (pp : 0<p) (qp : 0<q) (norm : p+q=1) :
    binomial_atom n j p q≤1 := by
  have series : (∑ r∈range (n+1),binomial_atom n r p q)=1 := by
    simpa [binomial_atom,norm,mul_comm,mul_left_comm,mul_assoc] using (add_pow p q n).symm
  rw [←series]
  exact single_le_sum (f:=fun r => binomial_atom n r p q) (fun r _ => by unfold binomial_atom;positivity) (mem_range.mpr (Nat.lt_succ_of_le fit))

variable (H K : Type*) [Fintype H] [Fintype K] [DecidableEq H] [DecidableEq K] [AddGroup H] [AddGroup K]
variable (m : Fin (Fintype.card H+1) → ℕ)

theorem product_entropy_identity (total : (∑ j,m j)=Fintype.card K) (weight : (∑ j,m j*j.val)=Fintype.card K)
    {p q : ℝ} (pp : 0<p) (qp : 0<q) :
    type_fraction (product_tile H K) (Fintype.card K) (proportions m (Fintype.card K))*
      binomial_atom (Fintype.card (H × K)) (Fintype.card K) p q*
      exp (Fintype.card K*divergence (Fintype.card H) p q (proportions m (Fintype.card K)))=word_mass m (Fintype.card K) := by
  let a := Fintype.card H
  let b := Fintype.card K
  have fit : b≤a*b := Nat.le_mul_of_pos_left b Fintype.card_pos
  have choose : (0:ℝ)<(a*b).choose b := by exact_mod_cast Nat.choose_pos fit
  rw [type_fraction,exact_product_count H K m total weight,Fintype.card_prod,binomial_atom,Nat.cast_mul,Nat.cast_prod]
  simp only [Nat.cast_pow]
  change ((Nat.multinomial univ m:ℝ)*(∏ j:Fin (a+1),(a.choose j.val:ℝ)^m j)/((a*b).choose b:ℝ))*
    (((a*b).choose b:ℝ)*(p^b*q^(a*b-b)))*exp (b*divergence a p q (proportions m b))=_
  calc
    _ = (Nat.multinomial univ m:ℝ)*(((∏ j:Fin (a+1),(a.choose j.val:ℝ)^m j)*(p^b*q^(a*b-b)))*
        exp (b*divergence a p q (proportions m b))) := by field_simp
    _ = _ := by rw [←binomial_product m total weight,tilted_product m Fintype.card_pos pp qp];rfl

theorem product_entropy_floor (total : (∑ j,m j)=Fintype.card K) (weight : (∑ j,m j*j.val)=Fintype.card K)
    {p q : ℝ} (pp : 0<p) (qp : 0<q) (norm : p+q=1) :
    1≤type_fraction (product_tile H K) (Fintype.card K) (proportions m (Fintype.card K))*
      exp (Fintype.card K*divergence (Fintype.card H) p q (proportions m (Fintype.card K)))*
      (factor_bound (Fintype.card K))^(occupied m).card := by
  have low := word_mass_floor m Fintype.card_pos total
  rw [←product_entropy_identity H K m total weight pp qp] at low
  have fit : Fintype.card K≤Fintype.card (H × K) := by
    rw [Fintype.card_prod];exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have frac : 0≤type_fraction (product_tile H K) (Fintype.card K) (proportions m (Fintype.card K)) := by unfold type_fraction;positivity
  have fpos : 0≤(factor_bound (Fintype.card K))^(occupied m).card := by unfold factor_bound;positivity
  have h := mul_le_mul_of_nonneg_left (atom_le_one fit pp qp norm) frac
  rw [mul_one] at h
  exact low.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (exp_pos _).le) fpos)

end Green51OccupancyTypes

#print axioms Green51OccupancyTypes.atom_le_one
#print axioms Green51OccupancyTypes.product_entropy_identity
#print axioms Green51OccupancyTypes.product_entropy_floor
