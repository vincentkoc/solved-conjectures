import Erdos722PencilEmbeddingTransport

/-! Field embeddings carry each complete subline to a complete target
subline of the same order. The source and target scalar subfields need
only have equal finite cardinalities. -/
namespace Erdos722.SublineEmbeddings
open OnePoint Finset Matrix SublinePencils TwoPunctures
variable {K L : Type*} [Field K] [Field L]

def fieldEmbedding (f : K →+* L) : OnePoint K ↪ OnePoint L where
  toFun := OnePoint.map f
  inj' := by
    intro x y
    cases x <;> cases y <;> simp [f.injective.eq_iff]

variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L]

omit [Fintype K] [Fintype L] in
theorem image_subline (E : Subfield K) [Fintype E] (f : K →+* L) (g : GL (Fin 2) K) :
    (Sublines.subline E.subtype (Equiv.refl _) g).map (fieldEmbedding f)=
      Sublines.subline (f.comp E.subtype) (Equiv.refl _) (g.map f) := by
  classical
  unfold Sublines.subline
  rw [map_eq_image,image_image]
  apply image_congr
  intro x _
  change (g • x.map E.subtype).map f=g.map f • x.map (f.comp E.subtype)
  rw [OnePoint.map_smul]
  cases x <;> rfl

theorem field_maps_block (E : Subfield K) (F : Subfield L) [Fintype E] [Fintype F]
    (size : Nat.card E=Nat.card F) (f : K →+* L) {B : Finset (OnePoint K)} (hB : B∈design E) :
    B.map (fieldEmbedding f)∈design F := by
  classical
  obtain ⟨g,rfl⟩ : ∃ g : GL (Fin 2) K,B=Sublines.subline E.subtype (Equiv.refl _) g := by
    simpa [design,Sublines.blocks] using hB
  rw [image_subline]
  apply (supports_of_order F.subtype _).mpr
  have member : Sublines.subline (f.comp E.subtype) (Equiv.refl _) (g.map f)∈
      Sublines.blocks (f.comp E.subtype) (Equiv.refl _) := by simp [Sublines.blocks]
  obtain ⟨support,hsize⟩ := (supports_of_order (f.comp E.subtype) _).mp member
  exact ⟨support,by rwa [←size]⟩

#print axioms fieldEmbedding
#print axioms image_subline
#print axioms field_maps_block
end Erdos722.SublineEmbeddings
