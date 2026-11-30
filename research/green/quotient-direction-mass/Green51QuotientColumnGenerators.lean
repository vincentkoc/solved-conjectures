import Green51TranslationColumnSpaces
import Green51DegreeBoundedProjectionBasis

/-! # Evaluation columns modulo a prescribed linear subspace -/

open scoped Pointwise

open Finset Submodule Module Green53ParityThreshold Green51PolynomialWitnesses
open scoped BigOperators Classical
namespace Green51QuotientDirections

theorem derivative_span {n : ℕ} (k : ℕ) (B : Finset (𝔽₂ n)) :
    ∃ U : Submodule F (Columns n (k + 1)),
      finrank F U ≤ B.card * Fintype.card (Sites n k) ∧
      ∀ w ∈ span F (B : Set (𝔽₂ n)),∀ x,column (k + 1) (x + w) - column (k + 1) x ∈ U := by
  classical
  let gen (a : (↑B : Type _) × Sites n k) := derivative k a.1.val (Pi.single a.2 1)
  let U := span F (Set.range gen)
  have small := finrank_range_le_card (R := F) gen
  refine ⟨U,by simpa [U,Set.finrank] using small,?_⟩
  intro w within
  apply translation_generators _ U B _ within
  intro u ub x
  rw [degree_step,add_sub_cancel_left]
  let v := column k x
  have expand : (∑ j : Sites n k,v j • (Pi.single j 1 : Columns n k)) = v := by
    ext i
    simp [Finset.sum_apply,Pi.single_apply,Pi.smul_apply,smul_eq_mul]
  change derivative k u v ∈ U
  rw [←expand,map_sum]
  apply U.sum_mem
  intro j _
  rw [map_smul]
  exact U.smul_mem _ (subset_span (Set.mem_range_self (f := gen) (⟨u,ub⟩,j)))

end Green51QuotientDirections

#print axioms Green51QuotientDirections.derivative_span
