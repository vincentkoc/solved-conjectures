import Green51RelationDualSpan

/-! # Choosing five column evaluations as a basis -/

namespace Green51FiveColumns
open Finset Green53ParityThreshold Green51DirectionColumns
open scoped Classical
variable {G:Type*} [AddCommGroup G] [Module F G] {I:Type*} [Fintype I]

theorem basis_labels (v:I → G) (dim:Module.finrank F (matrix v).ker=5) :
    ∃ L:Module.Dual F (matrix v).ker ≃ₗ[F] (Fin 5 → F),
      ∀ i:Fin 5,∃ j:I,L (col v j)=Pi.single i 1 := by
  classical
  let span : (⊤:Submodule F (Module.Dual F (matrix v).ker))≤Submodule.span F (Set.range (col v)) := (column_span v).ge
  let b := Module.Basis.ofSpan span
  have sub := Module.Basis.ofSpan_subset span
  let ix := (linearIndepOn_empty F id).extend (Set.empty_subset (Set.range (col v)))
  let basis : Module.Basis ix F _ := b
  letI : Fintype ix := Fintype.ofFinite _
  have card : Fintype.card ix=5 := by rw [←Module.finrank_eq_card_basis basis,Subspace.dual_finrank_eq,dim]
  let e := Fintype.equivFinOfCardEq card
  let c := basis.reindex e
  refine ⟨c.equivFun,fun i => ?_⟩
  have mem : c i∈Set.range (col v) := sub ⟨e.symm i,by change basis (e.symm i)=(basis.reindex e) i;rw [Module.Basis.reindex_apply]⟩
  obtain ⟨j,eq⟩ := mem
  refine ⟨j,?_⟩
  rw [eq]
  funext j
  simp [Module.Basis.equivFun_self,Pi.single_apply,eq_comm]

end Green51FiveColumns

#print axioms Green51FiveColumns.basis_labels
