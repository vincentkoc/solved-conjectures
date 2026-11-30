import Erdos722InvariantCosetLinks
import Erdos722ConditionalPairCapacity
import Erdos722InvolutionPairDimensions

/-! Conditional on prescribed point labels, the images of an additional
fixed block use at most half as many free orbit representatives as free points. -/
namespace Erdos722.PrescribedInvolution
open Finset Equiv OddRegularPoisson CyclicPacking RegularPacking
open scoped Classical
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

theorem fixed_image_extensions {U A B : Finset X} (same : A.card=B.card) (V : Finset (Perm X))
    (agree : ∀ g∈V,∀ h∈V,∀ x∈U,g x=h x)
    (hit : ∀ g∈V,A.map g.toEmbedding=B) :
    V.card≤A.card.factorial*(Fintype.card X-(U∪A).card).factorial := by
  classical
  let family (e : ↥A ≃ ↥B) := V.filter fun g => ∀ x : ↥A,g x.val=(e x).val
  have cover : V⊆univ.biUnion family := by
    intro g hg
    have iff_mem (x : X) : x∈A ↔ g x∈B := by simp [←hit g hg]
    let e := g.subtypeEquiv iff_mem
    exact mem_biUnion.mpr ⟨e,mem_univ _,mem_filter.mpr ⟨hg,fun _ => rfl⟩⟩
  have each (e : ↥A ≃ ↥B) : (family e).card≤(Fintype.card X-(U∪A).card).factorial := by
    apply completion_bound
    intro g hg h hh x hx
    obtain ⟨gm,gk⟩ := mem_filter.mp hg
    obtain ⟨hm,hk⟩ := mem_filter.mp hh
    rcases mem_union.mp hx with old|inside
    · exact agree g gm h hm x old
    · exact (gk ⟨x,inside⟩).trans (hk ⟨x,inside⟩).symm
  let eqv : ↥A ≃ ↥B := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using same)
  exact ((card_le_card cover).trans card_biUnion_le).trans
    ((sum_le_sum (fun e _ => each e)).trans_eq (by simp [Fintype.card_equiv eqv]))

private theorem fixed_block_size {G : Type*} [Group G] [Fintype G] {g : G} {k : ℕ}
    {B : Finset G} (hB : B∈fixedBlocks g k) : B.card=k :=
  (mem_powersetCard.mp (mem_filter.mp hB).1).2

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

theorem conditional_singleton_count {U A : Finset G} {r : ℕ} (size : A.card=2*r)
    {s : G} (order : orderOf s=2) (g : Perm G) (V : Finset (Perm G))
    (pin : V⊆pinnedFibre U g) (hit : ∀ h∈V,A.map h.toEmbedding∈fixedBlocks s (2*r)) :
    V.card≤(Fintype.card G)^((2*r-(A∩U).card)/2)*
      (A.card.factorial*(Fintype.card G-(U∪A).card).factorial) := by
  classical
  let S := (A∩U).map g.toEmbedding
  let T := (fixedBlocks s (2*r)).filter (S⊆·)
  let W := fun B : Finset G => V.filter fun h => A.map h.toEmbedding=B
  have covers : V⊆T.biUnion W := by
    intro h hh
    refine mem_biUnion.mpr ⟨A.map h.toEmbedding,mem_filter.mpr ⟨hit h hh,?_⟩,mem_filter.mpr ⟨hh,rfl⟩⟩
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    exact mem_map.mpr ⟨x,(mem_inter.mp hx).1,(mem_filter.mp (pin hh)).2 x (mem_inter.mp hx).2⟩
  have each (B : Finset G) (hB : B∈T) := fixed_image_extensions
    (size.trans (fixed_block_size (mem_filter.mp hB).1).symm) (W B)
    (fun h hh j hj x hx => ((mem_filter.mp (pin (mem_filter.mp hh).1)).2 x hx).trans
      ((mem_filter.mp (pin (mem_filter.mp hj).1)).2 x hx).symm) (fun _ h => (mem_filter.mp h).2)
  have num : T.card≤(Fintype.card G)^((2*r-(A∩U).card)/2) := by
    simpa only [T,S,card_map] using involution_extensions_bound order S r
  calc
    _ ≤ ∑ B∈T,(W B).card := (card_le_card covers).trans card_biUnion_le
    _ ≤ ∑ _B∈T,A.card.factorial*(Fintype.card G-(U∪A).card).factorial := sum_le_sum each
    _ = T.card*(A.card.factorial*(Fintype.card G-(U∪A).card).factorial) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ num

#print axioms fixed_image_extensions
#print axioms conditional_singleton_count
end
end Erdos722.PrescribedInvolution
