import Green33RationalModelLimit

/-! A fixed denominator simultaneously clears the degree and all integer
values of a rational polynomial. -/
namespace Green33PolynomialRigidity
open Polynomial

theorem denominator_grid (B:ℚ[X]) :
    ∃ d:ℤ,d≠0 ∧ ∃ P:ℤ[X],P.natDegree=B.natDegree ∧
       ∀ n:ℕ,((P.eval (n:ℤ):ℤ):ℚ)=(d:ℚ)*B.eval (n:ℚ) := by
  obtain ⟨d,non,P,fac⟩:=clear_denominator B
  have dn:(d:ℚ)≠0:=by exact_mod_cast non
  refine ⟨d,non,P,?_,fun n=>?_⟩
  · have eq:=congrArg natDegree fac
    rwa [natDegree_map_eq_of_injective (f:=Int.castRingHom ℚ) (by exact Int.cast_injective),natDegree_C_mul dn] at eq
  · let φ:=Int.castRingHom ℚ
    have eq:=congrArg (fun F:ℚ[X]=>F.eval (φ (n:ℤ))) fac
    change (P.map φ).eval (φ (n:ℤ))=(C (d:ℚ)*B).eval (φ (n:ℤ)) at eq
    rw [eval_map_apply,eval_mul,eval_C] at eq
    simpa [φ] using eq

#print axioms denominator_grid
end Green33PolynomialRigidity
