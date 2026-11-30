import Green39SparseSumFibres

/-! # Orient the matching of distinct pairs with a prescribed sum -/

open Finset Green39SparseSumFibres
open scoped Pointwise Classical

namespace Green39DisjointSumPatterns

variable {G : Type*} [Fintype G] [AddCommGroup G] [DecidableEq G]

noncomputable def rank (t : G) := Fintype.equivFin G t

def oriented (y : G) (B : Finset G) : Prop := ∀ t ∈ B, rank t < rank (y-t)
def ends (y : G) (B : Finset G) : Finset G := B ∪ B.image (fun t => y-t)

theorem ends_card (y : G) (B : Finset G) (ord : oriented y B) :
    (ends y B).card=2*B.card := by
  have disj : Disjoint B (B.image fun t => y-t) := by
    apply disjoint_left.mpr
    intro u hu hit
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hit
    have both := lt_trans (ord v hv) (ord _ hu)
    simp at both
  rw [ends,card_union_of_disjoint disj,card_image_of_injective _ (fun _ _ eq => sub_right_inj.mp eq),two_mul]

theorem extract {A : Finset G} {j : ℕ} (bad : ¬sparse A (2*j)) :
    ∃ y : G, ∃ B ∈ (univ : Finset G).powersetCard j, oriented y B ∧ ends y B ⊆ A := by
  classical
  simp only [sparse,not_forall,not_le] at bad
  obtain ⟨y,big⟩ := bad
  let E := A.filter fun t => y-t∈A ∧ rank t < rank (y-t)
  let pairs := A.offDiag.filter fun v => v.1+v.2=y
  have sub : pairs ⊆ E.image (fun t => (t,y-t)) ∪ E.image (fun t => (y-t,t)) := by
    intro v hv
    obtain ⟨hp,sum⟩ := mem_filter.mp hv
    obtain ⟨h₁,h₂,diff⟩ := mem_offDiag.mp hp
    have eq₁ : y-v.1=v.2 := by rw [←sum];abel
    have eq₂ : y-v.2=v.1 := by rw [←sum];abel
    have ne : rank v.1 ≠ rank v.2 := fun h => diff ((Fintype.equivFin G).injective h)
    rcases lt_or_gt_of_ne ne with lt|gt
    · apply mem_union_left
      apply mem_image.mpr
      exact ⟨v.1,mem_filter.mpr ⟨h₁,by rw [eq₁];exact ⟨h₂,lt⟩⟩,by simp [eq₁]⟩
    · apply mem_union_right
      apply mem_image.mpr
      exact ⟨v.2,mem_filter.mpr ⟨h₂,by rw [eq₂];exact ⟨h₁,gt⟩⟩,by simp [eq₂]⟩
  have lim : pairs.card ≤ E.card+E.card := (card_le_card sub).trans ((card_union_le ..).trans (Nat.add_le_add card_image_le card_image_le))
  change 2*j < pairs.card at big
  obtain ⟨B,be,bc⟩ := exists_subset_card_eq (show j ≤ E.card by omega)
  refine ⟨y,B,mem_powersetCard.mpr ⟨subset_univ _,bc⟩,fun t ht => (mem_filter.mp (be ht)).2.2,?_⟩
  intro t ht
  rcases mem_union.mp ht with h|h
  · exact (mem_filter.mp (be h)).1
  · obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    exact (mem_filter.mp (be hu)).2.1

#print axioms ends_card
#print axioms extract

end Green39DisjointSumPatterns
