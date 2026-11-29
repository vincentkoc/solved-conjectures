import HosoyaPolynomialMoments

/-! A repeated characteristic root cannot supply a polynomial-in-index factor
of a sum with two distinct nonzero frequencies. -/
namespace Arxiv.«2211.10788».HosoyaRecurrenceProducts
open Finsupp Polynomial
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

private def polyMoment (w : K →₀ K[X]) (n : ℕ) : K :=
  w.sum fun x f => x^n*f.eval (n:K)

omit [CharZero K] in
private theorem poly_add (u v : K →₀ K[X]) (n : ℕ) :
    polyMoment (u+v) n=polyMoment u n+polyMoment v n :=
  sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [mul_add])

omit [CharZero K] in
private theorem poly_single (a : K) (p : K[X]) (n : ℕ) :
    polyMoment (single a p) n=a^n*p.eval (n:K) :=
  sum_single_index (by simp)

private theorem coefficients_match {a b : K →₀ K[X]} (h : ∀ n : ℕ, polyMoment a n=polyMoment b n)
    {u : K} (nu : u≠0) : a u=b u := by
  classical
  let s := insert u (a.support ∪ b.support)
  have rep (g : K →₀ K[X]) (hg : g.support ⊆ s) (n : ℕ) :
      polyMoment g n=∑ x ∈ s, x^n*(g x).eval (n:K) := by
    apply Finset.sum_subset hg
    intro x _ hx
    simp [notMem_support_iff.mp hx]
  have eq (n : ℕ) : ∑ x ∈ s, x^n*((a x-b x).eval (n:K))=0 := by
    simp_rw [eval_sub,mul_sub]
    rw [Finset.sum_sub_distrib,←rep a (Finset.subset_union_left.trans (Finset.subset_insert ..)),
      ←rep b (Finset.subset_union_right.trans (Finset.subset_insert ..))]
    exact sub_eq_zero.mpr (h n)
  exact sub_eq_zero.mp (polynomial_coefficient (p:=fun x => a x-b x) eq (Finset.mem_insert_self ..) nu)

/-- A common polynomial-in-index factor of exponential-polynomial terms must be
constant as soon as the product has a nonzero constant coefficient at an isolated frequency. -/
theorem common_polynomial_constant {a b u v U V : K} {P Q R : K[X]}
    (uv : u≠v) (u0 : u≠0) (U0 : U≠0)
    (h : ∀ n : ℕ, P.eval (n:K) * (a^n*Q.eval (n:K)+b^n*R.eval (n:K))=u^n*U+v^n*V) :
    P.natDegree=0 := by
  classical
  have eq (n : ℕ) : polyMoment (single a (P*Q)+single b (P*R)) n =
      polyMoment (single u (C U)+single v (C V)) n := by
    simp only [poly_add,poly_single,eval_mul,eval_C]
    linear_combination h n
  have coeff := coefficients_match eq u0
  have cu : P ∣ C U := by
    have rhs : ((single u (C U)+single v (C V) : K →₀ K[X]) u) = C U := by simp [uv.symm]
    rw [←coeff.trans rhs,Finsupp.add_apply]
    apply dvd_add <;> simp only [single_apply] <;> split <;> simp
  have unit := isUnit_of_dvd_unit cu (isUnit_C.mpr (isUnit_iff_ne_zero.mpr U0))
  exact natDegree_eq_zero_of_isUnit unit

#print axioms common_polynomial_constant
end
end Arxiv.«2211.10788».HosoyaRecurrenceProducts
