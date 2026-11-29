import Green51DirectionColumns
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! # The relation budget on restrictions -/

namespace Green51Nullity
open Finset Green53ParityThreshold
open scoped Classical
variable {G : Type*} [AddCommGroup G] [Module F G] [DecidableEq G]
noncomputable abbrev rank (D : Finset G) := Module.finrank F (Submodule.span F (D : Set G))

theorem restrict {E D : Finset G} (sub : E ⊆ D) : E.card + rank D ≤ D.card + rank E := by
  classical
  let R := D \ E
  have un : (D : Set G) = (E:Set G) ∪ (R:Set G) := by
    ext x
    change x ∈ D ↔ x ∈ E ∨ x ∈ D \ E
    rw [mem_sdiff]
    by_cases hx : x ∈ E
    · simp [hx,sub hx]
    · simp [hx]
  have dims := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span F (E:Set G)) (Submodule.span F (R:Set G))
  have span : rank D ≤ rank E + rank R := by
    change Module.finrank F (Submodule.span F (D:Set G)) ≤ _
    rw [un,Submodule.span_union]
    exact dims
  have le : rank R ≤ R.card := finrank_span_finset_le_card (R:=F) R
  have partition : R.card + E.card = D.card := by simpa [R,Nat.sub_add_cancel (card_le_card sub)] using congrArg (· + E.card) (card_sdiff_of_subset sub)
  omega

omit [DecidableEq G] in
theorem dimension (D : Finset G) :
    Module.finrank F (Green51DirectionColumns.matrix (fun x:D => (x:G))).ker + rank D = D.card := by
  let A := Green51DirectionColumns.matrix (fun x:D => (x:G))
  have ra : A.range = Submodule.span F (D:Set G) := by
    rw [show A.range = _ from Fintype.range_linearCombination F (fun x : D => (x:G))]
    congr 1
    exact Subtype.range_coe
  have dim := A.finrank_range_add_finrank_ker
  rw [ra] at dim
  simpa [A,rank,add_comm,Module.finrank_fintype_fun_eq_card] using dim
end Green51Nullity

#print axioms Green51Nullity.rank
#print axioms Green51Nullity.restrict
#print axioms Green51Nullity.dimension
