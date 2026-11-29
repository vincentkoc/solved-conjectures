import Green51FourRelationGap

/-! # The span of the column evaluations -/

namespace Green51FiveColumns
open Finset Green53ParityThreshold Green51DirectionColumns Green51CriticalColours
open scoped Classical
variable {G:Type*} [AddCommGroup G] [Module F G] {I:Type*} [Fintype I]

theorem column_span (v:I → G) : Submodule.span F (Set.range (col v))=⊤ := by
  let W := Submodule.span F (Set.range (col v))
  have bot : W.dualCoannihilator=⊥ := by
    apply eq_bot_iff.mpr
    intro x hx
    change x=0
    apply Subtype.ext
    funext i
    exact (Submodule.mem_dualCoannihilator _).mp hx (col v i) (Submodule.subset_span ⟨i,rfl⟩)
  change W=⊤
  rw [←Subspace.dualCoannihilator_dualAnnihilator_eq (W:=W),bot]
  simp

end Green51FiveColumns

#print axioms Green51FiveColumns.column_span
