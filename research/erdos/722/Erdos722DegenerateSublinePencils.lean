import Erdos722AffinePencilBlocks

/-! At subfield order two and at the entire ambient field, a pencil test
imposes no restriction on point permutations. -/
namespace Erdos722.SublinePencils
open OnePoint Finset
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]

theorem sends_triple_pencil (E : Subfield K) [Fintype E] (ec : Fintype.card E=2)
    (u : Equiv.Perm (OnePoint K)) (t : OnePoint K) : sendsPencil E u t := by
  intro B hB _
  let D := Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))
  have card : B.card=3 := by rw [D.1 B hB,ec]
  have image : (B.map u.toEmbedding).card=3 := (card_map _).trans card
  obtain ⟨C,⟨hc,sub⟩,_⟩ := D.2 _ image
  have eq : B.map u.toEmbedding=C := eq_of_subset_of_card_le sub (by rw [image,D.1 C hc,ec])
  exact eq.symm ▸ hc

theorem sends_ambient_pencil (E : Subfield K) [Fintype E] (ec : Fintype.card E=Fintype.card K)
    (u : Equiv.Perm (OnePoint K)) (t : OnePoint K) : sendsPencil E u t := by
  classical
  intro B hB _
  have bc := (Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))).1 B hB
  have all : B=univ := eq_univ_of_card B (by rw [bc,ec];exact Fintype.card_option.symm)
  have img : B.map u.toEmbedding=univ := eq_univ_of_card _ (by rw [card_map,all,card_univ])
  rwa [img,←all]

#print axioms sends_triple_pencil
#print axioms sends_ambient_pencil
end Erdos722.SublinePencils
