import Green51MultipleBlockBounds
import Mathlib.Tactic

/-! # An exponential bound for independent marked blocks -/

open scoped Pointwise

open Finset Green51RectangularGraphFlats
namespace Green51PolynomialPopularFlats
open scoped Classical
variable {I A : Type*} [Fintype I] [Fintype A]

noncomputable def marked_weight (U : Finset A) (a : A) : ℕ := 1 + if a∈U then 1 else 0

theorem weight_product (U : Finset A) (f : I→A) :
    ∏ i, marked_weight U (f i)=2^(univ.filter fun i => f i∈U).card := by
  classical
  have single (i : I) : marked_weight U (f i)=2^(if f i∈U then 1 else 0 : ℕ) := by
    by_cases h : f i∈U <;> simp [marked_weight,h]
  simp only [single,Finset.prod_pow_eq_pow_sum,card_filter]

theorem exponential_sum (U : Finset A) :
    (∑ f : I→A, 2^(univ.filter fun i => f i∈U).card)=(Fintype.card A+U.card)^Fintype.card I := by
  classical
  have eq : ∑ a : A, marked_weight U a=Fintype.card A+U.card := by
    simp [marked_weight,sum_add_distrib]
  simp_rw [←weight_product]
  rw [←Fintype.prod_sum]
  simp only [eq,prod_const,card_univ]

theorem marked_tail (U : Finset A) (t : ℕ) :
    (many_sites I U t).card*2^t≤(Fintype.card A+U.card)^Fintype.card I := by
  classical
  calc
    _ = ∑ _f∈many_sites I U t, 2^t := by simp
    _ ≤ ∑ f∈many_sites I U t, 2^(univ.filter fun i => f i∈U).card :=
      sum_le_sum fun _ hf => Nat.pow_le_pow_right (by decide : 0<(2:ℕ)) (mem_filter.mp hf).2
    _ ≤ ∑ f : I→A, 2^(univ.filter fun i => f i∈U).card := sum_le_sum_of_subset_of_nonneg (subset_univ _) (by intros;positivity)
    _ = _ := exponential_sum U

theorem marked_frequency (U : Finset A) (t : ℕ) (pos : 0<Fintype.card A) :
    ((many_sites I U t).card:ℝ)/(Fintype.card A:ℝ)^Fintype.card I*(2:ℝ)^t≤
      Real.exp (Fintype.card I*((U.card:ℝ)/Fintype.card A)) := by
  let a : ℝ := Fintype.card A
  let c : ℝ := U.card
  let n := Fintype.card I
  have ap : 0<a := by dsimp [a];exact_mod_cast pos
  have raw : ((many_sites I U t).card:ℝ)*(2:ℝ)^t≤(a+c)^n := by dsimp [a,c,n];exact_mod_cast marked_tail (I:=I) U t
  have bound : 1+c/a≤Real.exp (c/a) := by linarith only [Real.add_one_le_exp (c/a)]
  have non : 0≤c/a := by dsimp [c,a];positivity
  change ((many_sites I U t).card:ℝ)/a^n*(2:ℝ)^t≤Real.exp ((n:ℝ)*(c/a))
  rw [div_mul_eq_mul_div,div_le_iff₀ (pow_pos ap n),Real.exp_nat_mul,←mul_pow]
  apply raw.trans
  apply pow_le_pow_left₀ (by dsimp [a,c];positivity)
  have z := mul_le_mul_of_nonneg_right bound ap.le
  rwa [add_mul,one_mul,div_mul_cancel₀ _ ap.ne'] at z

end Green51PolynomialPopularFlats

#print axioms Green51PolynomialPopularFlats.marked_weight
#print axioms Green51PolynomialPopularFlats.weight_product
#print axioms Green51PolynomialPopularFlats.exponential_sum
#print axioms Green51PolynomialPopularFlats.marked_tail
#print axioms Green51PolynomialPopularFlats.marked_frequency
