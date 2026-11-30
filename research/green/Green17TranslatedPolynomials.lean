import Mathlib

/-! # Degree and evaluation of affine polynomial substitutions -/

namespace Green17TranslatedPolynomials

open MvPolynomial Finset

variable {ι : Type*} {R : Type*} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
theorem substitution_degree {κ : Type*} (q : ι → MvPolynomial κ R) (hq : ∀ i, (q i).totalDegree ≤ 1)
    (p : MvPolynomial ι R) : (aeval q p).totalDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  apply totalDegree_finsetSum_le
  intro s hs
  rw [aeval_monomial]
  change (C (coeff s p) * ∏ i ∈ s.support, q i ^ s i).totalDegree ≤ _
  refine (totalDegree_mul ..).trans ?_
  rw [totalDegree_C,zero_add]
  refine (totalDegree_finsetProd ..).trans (le_trans ?_ (le_totalDegree hs))
  apply sum_le_sum
  intro i _
  exact (totalDegree_pow ..).trans (by simpa using Nat.mul_le_mul_left (s i) (hq i))

noncomputable def shift (x : ι → R) (p : MvPolynomial ι R) : MvPolynomial ι R :=
  aeval (fun i => C (x i)+X i) p

theorem shift_degree (x : ι → R) (p : MvPolynomial ι R) : (shift x p).totalDegree ≤ p.totalDegree :=
  substitution_degree _ (fun i => (totalDegree_add ..).trans (by simp)) p

omit [Nontrivial R] in
theorem shift_eval (x d : ι → R) (p : MvPolynomial ι R) : eval d (shift x p)=eval (x+d) p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [shift]
  | add p q hp hq => simpa only [shift,map_add,hp,hq] using congrArg₂ (·+·) hp hq
  | mul_X p i hp =>
    change eval d (aeval _ (p*X i))=_
    rw [map_mul,map_mul,map_mul,aeval_X,eval_X]
    change eval d (shift x p)*eval d (C (x i)+X i)=_
    simp [hp]

noncomputable def centered (x : ι → R) (p : MvPolynomial ι R) :=
  shift x p + C (-eval x p)

theorem centered_degree (x : ι → R) (p : MvPolynomial ι R) : (centered x p).totalDegree ≤ p.totalDegree :=
  (totalDegree_add ..).trans (max_le (shift_degree x p) (by simp))

omit [Nontrivial R] in
theorem centered_eval (x d : ι → R) (p : MvPolynomial ι R) :
    eval d (centered x p)=eval (x+d) p-eval x p := by simp [centered,shift_eval,sub_eq_add_neg]

end Green17TranslatedPolynomials

#print axioms Green17TranslatedPolynomials.substitution_degree
#print axioms Green17TranslatedPolynomials.shift
#print axioms Green17TranslatedPolynomials.shift_degree
#print axioms Green17TranslatedPolynomials.shift_eval
#print axioms Green17TranslatedPolynomials.centered
#print axioms Green17TranslatedPolynomials.centered_degree
#print axioms Green17TranslatedPolynomials.centered_eval
