import Erdos478TernaryGapDerivative
import Erdos478OddRootEvaluations

/-! On either centered branch only a single quadratic factor contributes
to the product of the derivatives over the roots. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharP K 3]

theorem first_slope_product {f : K[X]} (split : f.Splits) (monic : f.Monic)
    (odd : Odd f.natDegree) (h0 : f.eval 0 = -1) (h1 : f.eval 1 = -1)
    (hn : f.eval (-1) = -1) (m : ℕ)
    (form : f = X * ternaryCore ^ (m + 1) - 1) :
    (f.roots.map (fun a => f.derivative.eval a)).prod =
      (f.roots.map (fun a => a ^ 2 - (1 + ((m : K) + 1)))).prod := by
  have slopes (a : K) : f.derivative.eval a =
      (a ^ 3 - a) ^ m * a * (a ^ 2 - (1 + ((m : K) + 1))) := by
    rw [form, first_gap_derivative]
    simp only [ternaryCore, eval_mul, eval_pow, eval_sub, eval_add, eval_X, eval_one, eval_natCast]
    ring
  have lin : (f.roots.map (fun a => a)).prod = 1 := by
    simpa using odd_linear_root_product split monic odd h0
  simp only [slopes, Multiset.prod_map_mul, Multiset.prod_map_pow,
    odd_ternary_core_product split monic odd h0 h1 hn, lin, one_pow, one_mul]

theorem second_slope_product {f : K[X]} (split : f.Splits) (monic : f.Monic)
    (odd : Odd f.natDegree) (h0 : f.eval 0 = -1) (h1 : f.eval 1 = -1)
    (hn : f.eval (-1) = -1) (m : ℕ)
    (form : f = (X ^ 2 - 1) * ternaryCore ^ (m + 1) - 1) :
    (f.roots.map (fun a => f.derivative.eval a)).prod =
      -(f.roots.map (fun a => a ^ 2 + ((m : K) + 1))).prod := by
  let z (a : K) := (a ^ 3 - a) ^ m * (a ^ 2 - 1) * (a ^ 2 + ((m : K) + 1))
  have slopes (a : K) : f.derivative.eval a = -(z a) := by
    rw [form, second_gap_derivative]
    simp [ternaryCore, z]
  have q : (f.roots.map (fun a => a ^ 2 - 1)).prod = 1 := by
    simpa [h1, hn] using opposite_root_evaluations split monic 1
  have sign : (-1 : K) ^ f.roots.card = -1 := by
    rw [← split.natDegree_eq_card_roots]
    exact odd.neg_one_pow
  have replace : f.roots.map (fun a => f.derivative.eval a) = (f.roots.map z).map Neg.neg := by
    simp [Multiset.map_map, slopes]
  rw [replace, Multiset.prod_map_neg, Multiset.card_map, sign]
  simp only [z, Multiset.prod_map_mul, Multiset.prod_map_pow,
    odd_ternary_core_product split monic odd h0 h1 hn, q, one_pow, one_mul, neg_one_mul]

#print axioms first_slope_product
#print axioms second_slope_product
end
end Erdos478.PrimeLengthSieve
