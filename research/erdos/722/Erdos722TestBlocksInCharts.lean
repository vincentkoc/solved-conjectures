import Erdos722CommonPencilIncidences

/-! Test families on the original projective point set after moving
the source pole. Their complement in the pencil is the omitted class. -/
namespace Erdos722.ErasedDirections
open Finset Matrix OnePoint SublinePencils
open scoped Classical
variable {K : Type*} [Field K] [DecidableEq K] [Fintype K]
variable (E : Subfield K) [Fintype E]

def move (a : GL (Fin 2) K) (B : Finset (OnePoint K)) := B.map (MulAction.toPerm a).toEmbedding

omit [Fintype K] in
theorem move_cancel (a : GL (Fin 2) K) (B : Finset (OnePoint K)) : move a⁻¹ (move a B)=B := by
  have eq : (MulAction.toPerm a).toEmbedding.trans (MulAction.toPerm a⁻¹).toEmbedding=Function.Embedding.refl (OnePoint K) :=
    Function.Embedding.ext fun p ↦ inv_smul_smul a p
  simp only [move,Finset.map_map,eq,map_refl]

omit [Fintype K] in
theorem move_mem (a : GL (Fin 2) K) (B : Finset (OnePoint K)) (p : OnePoint K) : a • p∈move a B ↔ p∈B :=
  mem_map' (MulAction.toPerm a).toEmbedding

noncomputable def testsAt (a : GL (Fin 2) K) (d : K) := (tested E d).image (move a)
noncomputable def lossesAt (a : GL (Fin 2) K) (d : K) := (omitted E d).image (move a)

theorem test_count_at (a : GL (Fin 2) K) (d : K) : (testsAt E a d).card=(tested E d).card := by
  exact card_image_of_injective _ fun B C eq ↦ (move_cancel a B).symm.trans ((congrArg (move a⁻¹) eq).trans (move_cancel a C))

theorem partition_at (a : GL (Fin 2) K) (d : K) (B : Finset (OnePoint K)) :
    (B∈testsAt E a d ↔ B∈poleBlocks E (a • ∞) ∧ visible E d (move a⁻¹ B)) ∧
    (B∈lossesAt E a d ↔ B∈poleBlocks E (a • ∞) ∧ ¬visible E d (move a⁻¹ B)) := by
  have fwd {C : Finset (OnePoint K)} (h : C∈design E) (hi : ∞∈C) :
      move a C∈poleBlocks E (a • ∞) :=
    mem_filter.mpr ⟨sends_projective E a ∞ C h hi,(move_mem a C ∞).mpr hi⟩
  have back (h : B∈poleBlocks E (a • ∞)) :
      move a⁻¹ B∈design E ∧ ∞∈move a⁻¹ B := by
    obtain ⟨hb,hp⟩ := mem_filter.mp h
    exact ⟨sends_projective E a⁻¹ _ B hb hp,by simpa only [inv_smul_smul] using (move_mem a⁻¹ B _).mpr hp⟩
  have eq : move a (move a⁻¹ B)=B := by simpa only [inv_inv] using move_cancel a⁻¹ B
  constructor <;> constructor
  · intro h
    obtain ⟨C,hC,rfl⟩ := mem_image.mp h
    obtain ⟨dm,hi,vis⟩ := mem_filter.mp hC
    exact ⟨fwd dm hi,by rwa [move_cancel]⟩
  · rintro ⟨h,v⟩
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨(back h).1,(back h).2,v⟩,eq⟩
  · intro h
    obtain ⟨C,hC,rfl⟩ := mem_image.mp h
    obtain ⟨dm,hi,vis⟩ := mem_filter.mp hC
    exact ⟨fwd dm hi,by rwa [move_cancel]⟩
  · rintro ⟨h,v⟩
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨(back h).1,(back h).2,v⟩,eq⟩

theorem chart_membership (a : GL (Fin 2) K) (d : K) (B : Finset (OnePoint K)) :
    B∈testsAt E a d ↔ B∈poleBlocks E (a • ∞) ∧ B∉lossesAt E a d := by
  rw [(partition_at E a d B).1,(partition_at E a d B).2];tauto

#print axioms move
#print axioms move_cancel
#print axioms move_mem
#print axioms testsAt
#print axioms lossesAt
#print axioms test_count_at
#print axioms partition_at
#print axioms chart_membership
end Erdos722.ErasedDirections
