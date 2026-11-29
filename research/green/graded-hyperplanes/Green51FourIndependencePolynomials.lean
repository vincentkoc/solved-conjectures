import Green51CubeIndependencePolynomials

/-! # Explicit polynomials and coefficientwise domination -/

open scoped Pointwise

namespace Green51DirectionProfiles
open Green51DirectionCounts Finset Polynomial
open scoped Polynomial

noncomputable def edgeP : ℕ[X] := 1+2*X
noncomputable def squareP : ℕ[X] := 1+4*X+2*X^2
noncomputable def cubeP : ℕ[X] := 1+8*X+16*X^2+8*X^3+2*X^4
noncomputable def completeP : ℕ[X] := 1+4*X

theorem tile_polynomials : enumerator one=edgeP ∧ enumerator two=squareP ∧
    enumerator three=cubeP ∧ enumerator triangle=completeP := by
  rw [tiles.1,tiles.2.1,tiles.2.2.1,tiles.2.2.2]
  refine ⟨?_,?_,?_,?_⟩ <;>
    norm_num [table,edgeCounts,squareCounts,cubeCounts,completeCounts,Fin.sum_univ_succ,
      ← C_mul_X_pow_eq_monomial,edgeP,squareP,cubeP,completeP] <;> ring

theorem cube_remainder : cubeP=completeP^2 + (8*X^3+2*X^4) := by
  unfold cubeP completeP
  ring

theorem add_pow_coeff (P Q : ℕ[X]) (n j : ℕ) :
    (P^n).coeff j ≤ ((P+Q)^n).coeff j := by
  suffices ∃ R : ℕ[X], (P+Q)^n = P^n+R by
    obtain ⟨R,h⟩ := this
    rw [h,coeff_add]
    omega
  induction n with
  | zero => exact ⟨0,by simp⟩
  | succ n ih =>
    obtain ⟨R,h⟩ := ih
    refine ⟨P^n*Q+R*(P+Q),?_⟩
    rw [pow_succ,h,pow_succ]
    ring

end Green51DirectionProfiles

#print axioms Green51DirectionProfiles.edgeP
#print axioms Green51DirectionProfiles.squareP
#print axioms Green51DirectionProfiles.cubeP
#print axioms Green51DirectionProfiles.completeP
#print axioms Green51DirectionProfiles.tile_polynomials
#print axioms Green51DirectionProfiles.cube_remainder
#print axioms Green51DirectionProfiles.add_pow_coeff
