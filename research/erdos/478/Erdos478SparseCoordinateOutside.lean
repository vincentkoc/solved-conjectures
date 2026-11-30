import Erdos478SparseMomentMatrix

/-! A sparse polynomial with a nonzero nonconstant coefficient cannot return a high-degree point to its preceding field. -/
namespace Erdos478.SparseCoordinates
open Finset Polynomial
noncomputable section

theorem bounded_aeval_injective {E K : Type*} [Field E] [Field K] [Algebra E K]
    {x : K} {d : ℕ} (degree : d < (minpoly E x).natDegree)
    {P Q : E[X]} (p : P.natDegree ≤ d) (q : Q.natDegree ≤ d)
    (same : aeval x P = aeval x Q) : P = Q := by
  by_contra ne
  have van : aeval x (P-Q)=0 := by rw [map_sub,same,sub_self]
  have least := natDegree_le_of_dvd (minpoly.dvd E x van) (sub_ne_zero.mpr ne)
  exact (degree.trans_le least).not_ge ((natDegree_sub_le P Q).trans (max_le p q))

def sparsePolynomial {F : Type*} [Field F] {t : ℕ} (e : Fin t → ℕ) (c : Fin t → F) : F[X] :=
  ∑ j,monomial (e j) (c j)

theorem sparse_coefficient {F : Type*} [Field F] {t : ℕ} (e : Fin t → ℕ) (c : Fin t → F)
    (inj : Function.Injective e) (i : Fin t) : (sparsePolynomial e c).coeff (e i)=c i := by
  classical
  simp [sparsePolynomial,coeff_monomial,inj.eq_iff]

theorem sparse_degree_le {F : Type*} [Field F] {t d : ℕ} (e : Fin t → ℕ) (c : Fin t → F)
    (small : ∀ i,e i≤d) : (sparsePolynomial e c).natDegree≤d :=
  natDegree_sum_le_of_forall_le _ _ fun i _ => (natDegree_monomial_le _).trans (small i)

theorem sparse_value_outside {K : Type*} [Field K] [Algebra ℚ K] (E : IntermediateField ℚ K)
    {x : K} {d t : ℕ} (degree : d<(minpoly E x).natDegree)
    (e : Fin t → ℕ) (inj : Function.Injective e) (pos : ∀ i,0<e i) (small : ∀ i,e i≤d)
    (c : Fin t → K) (inside : ∀ i,c i∈E) (nc : c≠0) : sparseValue e c x∉E := by
  classical
  intro hx
  let co : Fin t → E := fun i => ⟨c i,inside i⟩
  let b : E := ⟨sparseValue e c x,hx⟩
  have v : aeval x (sparsePolynomial e co)=aeval x (C b) := by
    simp [sparsePolynomial,aeval_monomial,co,b,sparseValue]
  have eq := bounded_aeval_injective degree (sparse_degree_le e co small)
    (show (C b).natDegree≤d by simp) v
  apply nc
  funext i
  have h := congrArg (fun P : E[X] => P.coeff (e i)) eq
  rw [sparse_coefficient e co inj,coeff_C_of_ne_zero (pos i).ne'] at h
  exact congrArg Subtype.val h

#print axioms bounded_aeval_injective
#print axioms sparse_coefficient
#print axioms sparse_degree_le
#print axioms sparse_value_outside
end
end Erdos478.SparseCoordinates
