import Green51EvaluationSpanRepresentatives

/-! # A polynomial-size certificate for every missing affine fibre -/

open scoped Pointwise

open Finset Submodule Module Green53ParityThreshold
open scoped BigOperators Classical
namespace Green51PolynomialWitnesses

theorem count_sites (n k : ℕ) : Fintype.card (Sites n k) ≤ ∑ j ∈ range (k + 1),n.choose j := by
  classical
  let all := (range (k + 1)).biUnion (fun j => (univ : Finset (Fin n)).powersetCard j)
  let f (U : Sites n k) := U.val
  have sub : univ.image f ⊆ all := by
    rintro U h
    obtain ⟨P,_,rfl⟩ := mem_image.mp h
    exact mem_biUnion.mpr ⟨P.val.card,mem_range.mpr (by have := P.property;omega),
      mem_powersetCard.mpr ⟨subset_univ _,rfl⟩⟩
  have cap := (card_le_card sub).trans (card_biUnion_le (s := range (k + 1))
    (t := fun j => (univ : Finset (Fin n)).powersetCard j))
  rw [card_image_of_injective _ (show Function.Injective f from Subtype.val_injective),card_univ] at cap
  simpa using cap

theorem rank_bound {n : ℕ} (k : ℕ) (D : Finset (𝔽₂ n)) :
    evaluationRank k D ≤ ∑ j ∈ range (k + 1),n.choose j := by
  have ambient : Module.finrank F (Columns n k) = Fintype.card (Sites n k) := by
    simp [Columns]
  exact (Submodule.finrank_le (span F (column k '' (D : Set (𝔽₂ n))))).trans
    (ambient ▸ count_sites n k)

end Green51PolynomialWitnesses

#print axioms Green51PolynomialWitnesses.count_sites
#print axioms Green51PolynomialWitnesses.rank_bound
