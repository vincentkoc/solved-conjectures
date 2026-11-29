import Green51MaximumRoot
import Green51InverseCube

/-! # Maximum root size in every sufficient dimension -/

namespace Green51FibreGraphs
open Finset
open scoped Classical
theorem sharp_cube_maximum (m : ℕ) (hm : 0 < m) (R : Finset (Cube m)) (zero : 0 ∈ R) :
    ∃ T C, Green51FibreDefect.Good R T ∧ (∀ U, Green51FibreDefect.Good R U → U.card ≤ T.card) ∧
      Green51FibreDefect.Cover R C ∧ C.card ≤ R.card ∧
      (∀ B, Green51FibreDefect.Cover R B → Green51FibreDefect.cost T.card C ≤ Green51FibreDefect.cost T.card B) ∧
      ∀ n, min (2*m) (m+2) ≤ n → ∃ A : Finset (Cube n×Cube m), Exact R A ∧
        A.card+Green51FibreDefect.cost T.card C = 2^n*T.card ∧
        ∀ U : Finset (Cube n×Cube m), Exact R U → U.card ≤ A.card := by
  classical
  obtain ⟨T, C, ht, cap, cov, few, cheap, all⟩ := maximum_size zero
  refine ⟨T, C, ht, cap, cov, few, cheap, fun n room => ?_⟩
  have choose : ∃ f : Cube n → Cube m, Complete f := by
    rcases min_le_iff.mp room with h|h
    · exact cube_complete m n hm h
    · by_cases large : 2 ≤ m
      · exact inverse_cube_complete _ _ large h
      · exact cube_complete m n hm (by omega)
  obtain ⟨f, h⟩ := choose
  have card (i : ℕ) : Fintype.card (Cube i) = 2^i := by simp [Cube, Fintype.card_fun, F]
  have fit : R.card ≤ Fintype.card (Cube n) := by
    apply (card_le_univ R).trans
    rw [card, card]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  simpa only [card] using all (Cube n) f h fit
end Green51FibreGraphs

#print axioms Green51FibreGraphs.sharp_cube_maximum
