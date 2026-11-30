import Green51TranslatePackingCounts

/-! # A finite upper bound for complete mixed sums at the counting threshold -/

open scoped Pointwise

open Finset
namespace Green51ExactTilingMenus
open scoped Classical Pointwise
variable {G : Type*} [AddGroup G] [DecidableEq G] [Fintype G]

noncomputable def covers (D : Finset (Finset G)) (b : ℕ) :=
  (univ.powersetCard b).filter fun B => ∃ A∈D,B+A=univ

theorem cover_iff_packing {A B : Finset G} (order : Fintype.card G=B.card*A.card) :
    B+A=univ ↔ packing B A := by
  rw [pack_card,←order]
  exact (card_eq_iff_eq_univ _).symm

theorem cover_count (D : Finset (Finset G)) {a b : ℕ} (ap : 0<a) (order : Fintype.card G=b*a)
    (shape : ∀ A∈D,A.card=a) : (covers D b).card≤D.card*a^b := by
  classical
  have sub : covers D b⊆D.biUnion (fun A => packings A b) := by
    intro B hb
    obtain ⟨sz,A,mem,full⟩ := mem_filter.mp hb
    have card := (mem_powersetCard.mp sz).2
    have bound : Fintype.card G=B.card*A.card := by rw [order,card,shape A mem]
    exact mem_biUnion.mpr ⟨A,mem,mem_packings.mpr ⟨card,(cover_iff_packing bound).mp full⟩⟩
  refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
  calc (∑ A∈D,(packings A b).card) ≤ ∑ _A∈D,a^b := by
         apply sum_le_sum
         intro A mem
         have sz := shape A mem
         have non := card_pos.mp (sz ▸ ap : 0<A.card)
         simpa [sz] using packing_count non (show Fintype.card G=b*A.card by rw [sz,order]) b
       _ = D.card*a^b := by simp

end Green51ExactTilingMenus

#print axioms Green51ExactTilingMenus.covers
#print axioms Green51ExactTilingMenus.cover_iff_packing
#print axioms Green51ExactTilingMenus.cover_count
