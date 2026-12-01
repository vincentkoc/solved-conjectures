import CunninghamJonesMixedFactorSeparation

/-! Squaring the variable preserves separability when the constant term is nonzero. -/
namespace CunninghamChain.JonesMixedShiftFields
open Polynomial Finset
open scoped Classical
noncomputable section

theorem separable_at_square {p : ℚ[X]} (sep : p.Separable) (nz : p.eval 0≠0) :
    (p.comp (X^2)).Separable := by
  let q : ℚ[X] := X^2
  have deriv : IsCoprime (p.comp q) (p.derivative.comp q) :=
    (show IsCoprime p p.derivative from sep).map (compRingHom q)
  have variablePrime : IsCoprime (p.comp q) X := by
    rcases (irreducible_X (R:=ℚ)).isCoprime_or_dvd (p.comp q) with yes|no
    · exact yes.symm
    · have z := X_dvd_iff.mp no
      exact (nz (by simpa [coeff_zero_eq_eval_zero,q] using z)).elim
  have scalar : IsCoprime (p.comp q) (C (2:ℚ)) :=
    ⟨0,C (1/2),by rw [zero_mul,zero_add,←C_mul];norm_num⟩
  have dq : q.derivative=C (2:ℚ)*X := by simp [q,derivative_pow]
  change IsCoprime (p.comp q) (p.comp q).derivative
  rw [derivative_comp,dq]
  exact (scalar.mul_right variablePrime).mul_right deriv

theorem normalized_separable (H : ℕ) (S : Finset ℕ) (inside : ∀ k∈S,k/2≤H) :
    (bank ℚ H S).Separable := by
  let p := ∏ k∈S,baseAtom ℚ H k
  have sep : p.Separable := separable_prod'
    (fun i hi j hj ne => base_coprime (inside i hi) (inside j hj) ne)
    (fun k _ => (base_irreducible H k).separable)
  have nz : p.eval 0≠0 := by
    dsimp [p];rw [eval_prod];exact prod_ne_zero_iff.mpr (fun k _ => base_zero H k)
  have eq : p.comp (X^2)=bank ℚ H S := by
    change compRingHom (X^2) (∏ k∈S,baseAtom ℚ H k)=_
    rw [map_prod]
    rfl
  exact eq ▸ separable_at_square sep nz

theorem bank_nonsquare (H : ℕ) {S : Finset ℕ} (ne : S.Nonempty) (inside : ∀ k∈S,k/2≤H) :
    ¬IsSquare (bank ℤ H S) := by
  rintro ⟨q,eq⟩
  let f := Int.castRingHom ℚ
  have h := congrArg (Polynomial.map f) eq
  rw [bank_map,Polynomial.map_mul] at h
  have unit := isUnit_of_self_mul_dvd_separable (normalized_separable H S inside) (dvd_of_eq h.symm)
  have small := natDegree_eq_zero_of_isUnit unit
  have deg := (bank_shape ℚ H S).2
  rw [h] at deg
  have upper : ((q.map f)*(q.map f)).natDegree≤(q.map f).natDegree+(q.map f).natDegree := natDegree_mul_le
  have pos := (half_bounds ne).1
  omega

#print axioms normalized_separable
#print axioms bank_nonsquare
end
end CunninghamChain.JonesMixedShiftFields
