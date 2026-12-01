import GoodmanRationalLagrange

/-! Exact extrapolation weights for equally spaced integer nodes. -/
open Finset
namespace GoodmanConjecture.RationalCoefficients

private theorem falling (n p : ℕ) (h : p ≤ n) :
    (∏ j ∈ range p, |(n : ℝ)-j|)*(n-p).factorial=n.factorial := by
  have eq : (∏ j ∈ range p, |(n : ℝ)-j|) = (n.descFactorial p : ℝ) := by
    rw [Nat.descFactorial_eq_prod_range,Nat.cast_prod]
    refine prod_congr rfl fun j hj => ?_
    have le : j ≤ n := (mem_range.mp hj).le.trans h
    rw [Nat.cast_sub le,abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast le))]
  rw [eq,mul_comm]
  exact_mod_cast Nat.factorial_mul_descFactorial h

private theorem node_product {p i : ℕ} (hi : i < p) :
    (∏ j ∈ (range p).erase i, |(i : ℝ)-j|) = i.factorial*((p-1-i).factorial : ℝ) := by
  have hp : i+1 ≤ p := hi
  clear hi
  induction p, hp using Nat.le_induction with
  | base =>
    rw [range_add_one,erase_insert (by simp)]
    have eq := falling i i le_rfl
    simpa using eq
  | succ p hp ih =>
    rw [range_add_one,erase_insert_of_ne (by omega : p ≠ i),prod_insert (by simp),ih]
    have ix : p+1-1-i=(p-1-i)+1 := by omega
    rw [ix,Nat.factorial_succ,Nat.cast_mul,Nat.cast_add_one]
    rw [abs_of_nonpos (sub_nonpos.mpr (by exact_mod_cast hp.trans' (Nat.le_succ i)))]
    have v : ((p-1-i : ℕ) : ℝ)+1 = (p : ℝ)-i := by
      have eq : (p-1-i)+1+i=p := by omega
      have ee : ((p-1-i : ℕ) : ℝ)+1+i=p := by exact_mod_cast eq
      linarith
    rw [v]
    ring

/-- Absolute value of the Lagrange basis at a later node, indexed from zero. -/
noncomputable def weight (p n i : ℕ) : ℝ :=
  n.factorial / ((n-p).factorial*i.factorial*(p-1-i).factorial*((n : ℝ)-i))

theorem basis_weight {p n i : ℕ} (hi : i < p) (hn : p ≤ n) :
    |(Lagrange.basis (range p) (fun j : ℕ => (j : ℝ)) i).eval (n : ℝ)| = weight p n i := by
  have lt : (i : ℝ) < n := by exact_mod_cast lt_of_lt_of_le hi hn
  rw [Lagrange.eval_basis_not_at_node (mem_range.mpr hi) (ne_of_gt lt),
    Lagrange.nodalWeight_eq_eval_nodal_erase_inv, Lagrange.eval_nodal, Lagrange.eval_nodal]
  simp only [abs_mul,abs_inv,Finset.abs_prod]
  rw [node_product hi,abs_of_pos (sub_pos.mpr lt)]
  have f := falling n p hn
  have nz : ((n-p).factorial : ℝ) ≠ 0 := by positivity
  unfold weight
  rw [← f]
  field_simp

theorem explicit_extrapolation {p n : ℕ} (hp : 0 < p) (hn : p ≤ n) {a : ℕ → ℂ}
    (ha : Contractive p a) :
    ‖a n‖ ≤ ∑ i ∈ range p, weight p n i*‖a i‖ := by
  apply (lagrange_extrapolation hp ha (by omega : p ≤ n+1)).trans
  unfold majorant
  rw [Lagrange.interpolate_apply,Polynomial.eval_finsetSum]
  apply Finset.sum_le_sum
  intro i hi
  rw [Polynomial.eval_mul,Polynomial.eval_C]
  apply (le_abs_self _).trans_eq
  rw [abs_mul,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (norm_nonneg _),basis_weight (mem_range.mp hi) hn,mul_comm]

#print axioms GoodmanConjecture.RationalCoefficients.basis_weight
#print axioms GoodmanConjecture.RationalCoefficients.explicit_extrapolation
end GoodmanConjecture.RationalCoefficients
