import Green53ProductColourSupports

/-! # Relabelling samples of doubled cells in a numbered partition -/

open scoped Pointwise

open Function Finset
open scoped Classical Pointwise
namespace Green53ColourProducts

variable {U V I : Type*}

def numbered_cell (q : U → V) (e : V ≃ I) (i : I) := cell q (e.symm i)

theorem partition_numbering (q : U → V) (e : V ≃ I) :
    (⋃ i,numbered_cell q e i)=Set.univ ∧ Pairwise (Disjoint on numbered_cell q e) := by
  constructor
  · exact Set.eq_univ_of_forall (fun x => Set.mem_iUnion.mpr ⟨e (q x),by simp [numbered_cell,cell]⟩)
  · intro i j ne
    exact Set.disjoint_left.mpr (fun {x} hi hj => ne (e.symm.injective
      ((show q x=e.symm i from hi).symm.trans hj)))

theorem listed_intersection [Add U] (q : U → V) (e : V ≃ I) (Y : Finset V) :
    (⋂ i∈e.finsetCongr Y,numbered_cell q e i + numbered_cell q e i) =
      selected_doubles q (Y : Set V) := by
  ext z
  simp only [Set.mem_iInter,Equiv.finsetCongr_apply,Finset.mem_map,Function.Embedding.coeFn_mk,
    selected_doubles,Set.mem_setOf_eq,Finset.mem_coe]
  constructor
  · intro all y hy
    simpa [numbered_cell] using all (e y) ⟨y,hy,rfl⟩
  · rintro all i ⟨y,hy,rfl⟩
    simpa [numbered_cell] using all y hy

end Green53ColourProducts

#print axioms Green53ColourProducts.numbered_cell
#print axioms Green53ColourProducts.partition_numbering
#print axioms Green53ColourProducts.listed_intersection
