import Mathlib.Algebra.MvPolynomial.SchwartzZippel

/-! # The number of vanishing polarized trace coefficients over a finite field -/

open scoped Pointwise

open Finset Fintype MvPolynomial
open scoped Classical

namespace Green51ReducedTrace

theorem root_count {K : Type*} [Field K] [Fintype K] [DecidableEq K] {n : ℕ}
    {P : MvPolynomial (Fin n) K} (ne : P ≠ 0) :
    (univ.filter (fun x : Fin n → K => eval x P = 0)).card * Fintype.card K ≤
      P.totalDegree*(Fintype.card K)^n := by
  classical
  have z := schwartz_zippel_totalDegree ne (univ : Finset K)
  have full : (piFinset fun _ : Fin n => (univ : Finset K)) = univ := by ext x; simp
  rw [full,card_univ] at z
  have q : 0 < (Fintype.card K : ℚ≥0) := by exact_mod_cast Fintype.card_pos
  have h := (div_le_div_iff₀ (pow_pos q n) q).mp z
  exact_mod_cast h

end Green51ReducedTrace

#print axioms Green51ReducedTrace.root_count
