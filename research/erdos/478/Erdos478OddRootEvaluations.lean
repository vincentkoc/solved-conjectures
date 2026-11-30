import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Tactic

/-! Products over splitting roots reduce the surviving quadratic derivative
factor to two evaluations. No separability assumption is needed. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

theorem opposite_root_evaluations {f : K[X]} (split : f.Splits) (monic : f.Monic) (z : K) :
    (f.roots.map (fun a => a ^ 2 - z ^ 2)).prod = f.eval z * f.eval (-z) := by
  rw [split.eval_eq_prod_roots_of_monic monic z, split.eval_eq_prod_roots_of_monic monic (-z),
    ← Multiset.prod_map_mul]
  apply congrArg Multiset.prod
  apply Multiset.map_congr rfl
  intro a _
  ring

theorem odd_linear_root_product {f : K[X]} (split : f.Splits) (monic : f.Monic)
    (odd : Odd f.natDegree) {z : K} (at_z : f.eval z = -1) :
    (f.roots.map (fun a => a - z)).prod = 1 := by
  have value := split.eval_eq_prod_roots_of_monic monic z
  have sign : (-1 : K) ^ f.roots.card = -1 := by
    rw [← split.natDegree_eq_card_roots]
    exact odd.neg_one_pow
  have h := Multiset.prod_map_neg (f.roots.map (z - ·))
  simpa [Multiset.map_map, Function.comp_def, sign, ← value, at_z] using h

theorem odd_ternary_core_product {f : K[X]} (split : f.Splits) (monic : f.Monic)
    (odd : Odd f.natDegree) (zero : f.eval 0 = -1) (one : f.eval 1 = -1)
    (neg : f.eval (-1) = -1) :
    (f.roots.map (fun a => a ^ 3 - a)).prod = 1 := by
  have factor (a : K) : a ^ 3 - a = (a - 0) * (a - 1) * (a - (-1)) := by ring
  simp only [factor, Multiset.prod_map_mul]
  rw [odd_linear_root_product split monic odd zero, odd_linear_root_product split monic odd one,
    odd_linear_root_product split monic odd neg, one_mul, one_mul]

#print axioms opposite_root_evaluations
#print axioms odd_linear_root_product
#print axioms odd_ternary_core_product
end
end Erdos478.PrimeLengthSieve
