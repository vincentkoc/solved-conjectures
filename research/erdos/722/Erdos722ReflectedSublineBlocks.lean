import Erdos722FieldImagesOfSublines

/-! The Steiner uniqueness axiom reflects membership of complete blocks
along field embeddings once the scalar-field orders agree. -/
namespace Erdos722.SublineEmbeddings
open OnePoint Finset SublinePencils TwoPunctures
variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L]

theorem field_block_iff (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (size : Nat.card E=Nat.card F) (f : K →+* L) (B : Finset (OnePoint K)) :
    B.map (fieldEmbedding f)∈design F ↔ B∈design E := by
  classical
  refine ⟨fun hm ↦ ?_,field_maps_block E F size f⟩
  let i := fieldEmbedding f
  have card := ((supports_of_order F.subtype _).mp hm).2
  rw [card_map,←size,Nat.card_eq_fintype_card] at card
  have two := Fintype.one_lt_card (α:=E)
  obtain ⟨T,tB,hT⟩ := exists_subset_card_eq (s:=B) (n:=3) (by omega)
  obtain ⟨A,⟨hA,tA⟩,_⟩ := (Sublines.blocks_isBlockDesign E.subtype (Equiv.refl (OnePoint K))).2 T hT
  obtain ⟨C,_,uniq⟩ := (Sublines.blocks_isBlockDesign F.subtype (Equiv.refl (OnePoint L))).2
    (T.map i) ((card_map _).trans hT)
  have e : B.map i=A.map i := (uniq _ ⟨hm,map_subset_map.mpr tB⟩).trans
    (uniq _ ⟨field_maps_block E F size f hA,map_subset_map.mpr tA⟩).symm
  exact (Finset.map_injective i e).symm ▸ hA

theorem lift_pencil_iff (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (size : Nat.card E=Nat.card F) (f : K →+* L) (v : Equiv.Perm (OnePoint K)) (t : OnePoint K) :
    mapsPencil E F (v.toEmbedding.trans (fieldEmbedding f)) t ↔ sendsPencil E v t := by
  constructor <;> intro h B hB ht
  · apply (field_block_iff E F size f _).mp
    rw [Finset.map_map]
    exact h B hB ht
  · have hm := field_maps_block E F size f (h B hB ht)
    rwa [Finset.map_map] at hm

#print axioms field_block_iff
#print axioms lift_pencil_iff
end Erdos722.SublineEmbeddings
