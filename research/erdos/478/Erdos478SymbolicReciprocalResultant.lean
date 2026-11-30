import Erdos478ReciprocalTupleRows
import Erdos478MultivariateWeightHeight

/-! For prescribed Sylvester matrix sizes the reciprocal resultant is a single polynomial in the weights. -/
namespace Erdos478.ProjectiveErasures
open Polynomial Finset NumberField
noncomputable section

def symbolicNumerator {R σ : Type*} [CommRing R] {s : ℕ} (ι : Fin s → σ)
    (x : Fin s → R) : (MvPolynomial σ R)[X] :=
  ∑ i,C (MvPolynomial.X (ι i)) * ∏ j∈univ.erase i,(X+C (MvPolynomial.C (x j)))

theorem eval_symbolic_numerator {R σ : Type*} [CommRing R] {s : ℕ} (ι : Fin s → σ)
    (x : Fin s → R) (u : σ → ℤ) :
    (symbolicNumerator ι x).map (MvPolynomial.eval (fun i => (u i:R))) =
      numerator (fun i => u (ι i)) x := by
  simp [symbolicNumerator,numerator,Polynomial.map_sum,Polynomial.map_prod]

def symbolicResultant {R : Type*} [CommRing R] {s n : ℕ} (z : Fin (s+n) → R) (m l : ℕ) :
    MvPolynomial (Fin s ⊕ Fin n) R :=
  (X*symbolicNumerator Sum.inl (fun i : Fin s => z (i.castAdd n))).resultant
    (symbolicNumerator Sum.inr (fun j : Fin n => z (j.natAdd s))) m l

theorem eval_symbolic_resultant {R : Type*} [CommRing R] {s n : ℕ} (z : Fin (s+n) → R)
    (m l : ℕ) (a : Fin s → ℤ) (b : Fin n → ℤ) :
    MvPolynomial.eval (fun i => ((Sum.elim a b i : ℤ) : R)) (symbolicResultant z m l) =
      (leftRow a z).resultant (rightRow b z) m l := by
  rw [symbolicResultant,←resultant_map_map]
  apply congrArg₂ (fun P Q : R[X] => P.resultant Q m l)
  · rw [Polynomial.map_mul,map_X,eval_symbolic_numerator Sum.inl _ (Sum.elim a b)]
    rfl
  · exact eval_symbolic_numerator Sum.inr _ (Sum.elim a b)

theorem resultant_house_bits {K : Type*} [Field K] [NumberField K] {s n : ℕ}
    (z : Fin (s+n) → K) : ∃ c : ℕ,∀ B (a : Fin s → ℤ) (b : Fin n → ℤ),
      (∀ i,(a i).natAbs≤B) → (∀ j,(b j).natAbs≤B) →
      house ((leftRow a z).resultant (rightRow b z)) ≤ (2:ℝ)^(c*(B+1)) := by
  classical
  choose C lim using fun d : Fin (s+2) × Fin (n+1) =>
    polynomial_house_bits (symbolicResultant z d.1.val d.2.val)
  refine ⟨univ.sup C,fun B a b ha hb => ?_⟩
  have ld : (leftRow a z).natDegree < s+2 := by
    have h := left_degree_bound a (fun i : Fin s => z (i.castAdd n))
    exact h.trans_lt (by omega)
  have rd : (rightRow b z).natDegree < n+1 := (numerator_degree _ _).trans_lt (Nat.lt_succ_self _)
  let d : Fin (s+2) × Fin (n+1) := (⟨_,ld⟩,⟨_,rd⟩)
  have bounds (i : Fin s ⊕ Fin n) : (Sum.elim a b i).natAbs≤B := by cases i with
    | inl i => exact ha i
    | inr j => exact hb j
  have bound := lim d B (Sum.elim a b) bounds
  rw [eval_symbolic_resultant] at bound
  exact bound.trans <| pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right _ (le_sup (f:=C) (mem_univ d)))
where
  left_degree_bound (a : Fin s → ℤ) (x : Fin s → K) :
      (X*numerator a x).natDegree ≤ s+1 :=
    natDegree_mul_le.trans (by rw [natDegree_X,Nat.add_comm];exact Nat.add_le_add_right (numerator_degree _ _) 1)

#print axioms eval_symbolic_numerator
#print axioms eval_symbolic_resultant
#print axioms resultant_house_bits
end
end Erdos478.ProjectiveErasures
