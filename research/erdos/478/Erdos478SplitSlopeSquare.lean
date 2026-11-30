import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Algebra.BigOperators.Ring.Multiset
import Mathlib.Tactic

/-! The signed product of the derivatives at all roots of a monic split
polynomial is a square. The induction includes roots with multiplicity. -/

namespace Erdos478.PrimeLengthSieve
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

private def rootPolynomial (s : Multiset K) : K[X] := (s.map (fun a => X - C a)).prod

private theorem rootPolynomial_cons (a : K) (s : Multiset K) :
    rootPolynomial (a ::ₘ s) = (X - C a) * rootPolynomial s := by
  simp [rootPolynomial]

private theorem rootPolynomial_eval (s : Multiset K) (a : K) :
    (rootPolynomial s).eval a = (s.map (a - ·)).prod := by
  simp [rootPolynomial, eval_multiset_prod, Multiset.map_map]

private theorem rootPolynomial_zero (s : Multiset K) {a : K} (ha : a ∈ s) :
    (rootPolynomial s).eval a = 0 := by
  obtain ⟨t, rfl⟩ := Multiset.exists_cons_of_mem ha
  simp [rootPolynomial_cons]

private def slopeProduct (s : Multiset K) : K :=
  (s.map (fun a => (rootPolynomial s).derivative.eval a)).prod

private theorem slopeProduct_cons (a : K) (s : Multiset K) :
    slopeProduct (a ::ₘ s) = (-1) ^ s.card * ((rootPolynomial s).eval a) ^ 2 * slopeProduct s := by
  let f := rootPolynomial s
  have reverse : (s.map (fun z => z - a)).prod = (-1) ^ s.card * f.eval a := by
    rw [show f.eval a = _ from rootPolynomial_eval s a]
    simpa [Multiset.map_map, Function.comp_def] using Multiset.prod_map_neg (s.map (a - ·))
  have m : s.map (fun z => (((X - C a) * f).derivative).eval z) =
      s.map (fun z => (z - a) * f.derivative.eval z) := by
    apply Multiset.map_congr rfl
    intro z hz
    simp [derivative_mul, show f.eval z = 0 from rootPolynomial_zero s hz]
  change ((a ::ₘ s).map (fun z => (rootPolynomial (a ::ₘ s)).derivative.eval z)).prod = _
  rw [rootPolynomial_cons, Multiset.map_cons, Multiset.prod_cons]
  change (((X - C a) * f).derivative.eval a) * _ = _
  rw [m, Multiset.prod_map_mul, reverse]
  simp only [derivative_mul, eval_add, derivative_sub, derivative_X, derivative_C, sub_zero,
    eval_mul, one_mul, eval_sub, eval_X, eval_C, sub_self, zero_mul, add_zero]
  change f.eval a * ((-1) ^ s.card * f.eval a * slopeProduct s) = _
  dsimp [f]
  ring

private theorem slopeProduct_signed (s : Multiset K) :
    ∃ d : K, slopeProduct s = (-1) ^ s.card.choose 2 * d ^ 2 := by
  induction s using Multiset.induction_on with
  | empty => exact ⟨1, by simp [slopeProduct]⟩
  | cons a s ih =>
    obtain ⟨d, hd⟩ := ih
    refine ⟨(rootPolynomial s).eval a * d, ?_⟩
    rw [slopeProduct_cons, hd, Multiset.card_cons, Nat.choose_succ_succ, Nat.choose_one_right,
      pow_add]
    ring

theorem split_derivative_product {f : K[X]} (split : f.Splits) (monic : f.Monic) :
    ∃ d : K, (f.roots.map (fun x => f.derivative.eval x)).prod =
      (-1) ^ f.natDegree.choose 2 * d ^ 2 := by
  obtain ⟨d, hd⟩ := slopeProduct_signed f.roots
  refine ⟨d, ?_⟩
  have h : rootPolynomial f.roots = f := (split.eq_prod_roots_of_monic monic).symm
  simpa only [slopeProduct, h, split.natDegree_eq_card_roots.symm] using hd

#print axioms split_derivative_product
end
end Erdos478.PrimeLengthSieve
