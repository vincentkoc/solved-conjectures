import Green51PolarDistinguishedExponent
import Green51PolarPolynomialZeros

/-! # Degree and nonvanishing of the polarized coefficient polynomial -/


open Finset Fintype MvPolynomial
open scoped Classical BigOperators

namespace Green51ReducedTrace

variable {K A : Type*} [Field K] [Fintype A] {s : ℕ}

noncomputable def polarCoefficient (b : A → Fin (s+1) → ℕ) (c : A → K) (L : ℕ) : MvPolynomial (Fin s) K :=
  ∑ a, ∑ e : Equiv.Perm (Fin (s+1)),monomial (exponent (b a) e L) ((c a)^(2^(L-b a (e 0))))

theorem coefficient_degree (b : A → Fin (s+1) → ℕ) (c : A → K) (L D : ℕ)
    (bound : ∀ a,weight (b a) ≤ D) : (polarCoefficient b c L).totalDegree ≤ (D-1)*2^L := by
  classical
  apply totalDegree_finsetSum_le
  intro a _
  apply totalDegree_finsetSum_le
  intro e _
  apply (totalDegree_monomial_le ..).trans
  rw [Finsupp.sum_fintype _ _ (by simp)]
  change (∑ i,exponent (b a) e L i) ≤ _
  rw [exponent_total]
  exact peak_le (bound a)

theorem distinguished_coefficient (b : A → Fin (s+1) → ℕ) (c : A → K) (L : ℕ) (t : A)
    (g : Equiv.Perm (Fin (s+1))) (largest : ∀ a,weight (b a) ≤ weight (b t))
    (unique : ∀ a,weight (b a) = weight (b t) → a = t) (large : 1 < weight (b t))
    (zero : b t (g 0) = 0) (injective : Function.Injective (b t)) :
    coeff (exponent (b t) g L) (polarCoefficient b c L) = (c t)^(2^L) := by
  classical
  have sep := distinguished b t g L largest unique large zero injective
  simp only [polarCoefficient,coeff_sum,coeff_monomial,sep]
  rw [Finset.sum_eq_single t]
  · simp [zero]
  · intro a _ ne; simp [ne]
  · simp

theorem coefficient_nonzero (b : A → Fin (s+1) → ℕ) (c : A → K) (L : ℕ) (t : A)
    (g : Equiv.Perm (Fin (s+1))) (largest : ∀ a,weight (b a) ≤ weight (b t))
    (unique : ∀ a,weight (b a) = weight (b t) → a = t) (large : 1 < weight (b t))
    (zero : b t (g 0) = 0) (injective : Function.Injective (b t)) (nonzero : c t ≠ 0) :
    polarCoefficient b c L ≠ 0 := by
  intro h
  have value := distinguished_coefficient b c L t g largest unique large zero injective
  rw [h,coeff_zero] at value
  exact (pow_ne_zero _ nonzero) value.symm

end Green51ReducedTrace

#print axioms Green51ReducedTrace.coefficient_degree
#print axioms Green51ReducedTrace.distinguished_coefficient
#print axioms Green51ReducedTrace.coefficient_nonzero
