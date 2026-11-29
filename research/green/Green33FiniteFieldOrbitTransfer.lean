import Mathlib

/-! Transfer polynomial implications from a finite field to any algebra
element fixed by the field-order Frobenius. -/
namespace Green33ExceptionalOrder
open Polynomial
open scoped Polynomial

theorem vanishing_dvd {K : Type} [Field K] [Fintype K] (P : K[X])
    (vanish : ∀ a:K, P.eval a=0) : (X^Fintype.card K-X) ∣ P := by
  let M : K[X] := X^Fintype.card K-X
  have mdeg : M.natDegree=Fintype.card K := FiniteField.X_pow_card_sub_X_natDegree_eq K Fintype.one_lt_card
  have mne : M≠0 := FiniteField.X_pow_card_sub_X_ne_zero K Fintype.one_lt_card
  have ev (a:K) : M.eval a=0 := by simp [M,FiniteField.pow_card]
  have rem : P%M=0 := by
    apply Polynomial.eq_zero_of_forall_eval_zero_of_natDegree_lt_card
    · intro a
      have e := congrArg (Polynomial.eval a) (EuclideanDomain.mod_add_div P M)
      simpa [ev,vanish] using e
    · rw [Cardinal.mk_fintype, Nat.cast_lt]
      rcases eq_or_ne (P%M) 0 with e|ne
      · simpa only [e,natDegree_zero] using (Fintype.card_pos : 0<Fintype.card K)
      rw [←mdeg]
      exact natDegree_lt_natDegree ne (degree_mod_lt _ mne)
  exact ⟨P/M,by simpa [rem] using (EuclideanDomain.mod_add_div P M).symm⟩

theorem transfer {K R : Type} [Field K] [Fintype K] [CommRing R] [Algebra K R]
    (F Q : K[X]) (x:R) (split : x^Fintype.card K=x) (root : aeval x F=0)
    (points : ∀ a:K,F.eval a=0 → Q.eval a=0) : aeval x Q=0 := by
  let P := Q*(1-F^(Fintype.card K-1))
  have d := vanishing_dvd P (by
    intro a
    by_cases e : F.eval a=0
    · simp [P,points a e]
    · simp [P,FiniteField.pow_card_sub_one_eq_one _ e])
  obtain ⟨W,hW⟩ := d
  have h:=congrArg (aeval x) hW
  have pos : Fintype.card K-1≠0 := by have := Fintype.one_lt_card (α:=K);omega
  simpa [P,root,split,pos] using h

#print axioms transfer
end Green33ExceptionalOrder
