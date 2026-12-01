import Green51ProjectedSurvivorTuples

/-! # Enumeration and horizontal rank of the surviving labels -/

open scoped Pointwise

open Finset Green51FibreBalance Green51SparseOrbitCounts Green51LabelledOmissions
open scoped Classical

namespace Green51LabelledCoverPaths

variable {α : Type*}

noncomputable def labelEquiv (S : Finset α) : Fin S.card ≃ S :=
  (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm

noncomputable def listing (S : Finset α) (i : Fin S.card) : α := (labelEquiv S i).val

theorem listing_injective (S : Finset α) : Function.Injective (listing S) :=
  Subtype.val_injective.comp (labelEquiv S).injective

theorem listing_set (S : Finset α) : tupleSet (listing S)=S := by
  ext p
  rw [tuple_mem]
  constructor
  · rintro ⟨i,rfl⟩
    exact (labelEquiv S i).property
  · intro hp
    refine ⟨(labelEquiv S).symm ⟨p,hp⟩,?_⟩
    simp [listing]

theorem listing_rank {V J : Type*} [AddCommGroup V] [Module F V]
    (H : Finset V) (C : Finset J) (S : Finset (V×J)) (sub : S ⊆ H ×ˢ C)
    (good : ¬weakProjection H C S) : tupleRank (Prod.fst ∘ listing S)=S.card := by
  apply le_antisymm (rank_le_length _)
  by_contra! lt
  apply good
  refine ⟨S.card,le_rfl,listing S,mem_filter.mpr ⟨?_,lt⟩,(listing_set S).le⟩
  exact (distinct_draws_mem _ _).mpr ⟨fun i => sub (labelEquiv S i).property,listing_injective S⟩

end Green51LabelledCoverPaths

#print axioms Green51LabelledCoverPaths.labelEquiv
#print axioms Green51LabelledCoverPaths.listing
#print axioms Green51LabelledCoverPaths.listing_injective
#print axioms Green51LabelledCoverPaths.listing_set
#print axioms Green51LabelledCoverPaths.listing_rank
