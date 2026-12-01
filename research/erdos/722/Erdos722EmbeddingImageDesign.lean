import Erdos722TwoPencilEmbeddings
import Erdos722RefinementBlockCounts

/-! The distinct possible image sets themselves form the classical Steiner
subline design on the target, now recognized from the two prescribed pencils. -/
namespace Erdos722.SublineEmbeddings
open OnePoint Matrix Finset SublinePencils TwoPunctures
open scoped Classical
variable {K L : Type*} [Field K] [Field L]
variable [DecidableEq K] [Fintype K] [DecidableEq L] [Fintype L]

noncomputable def acceptedImages
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (t s : OnePoint K) : Finset (Finset (OnePoint L)) :=
  univ.filter fun B ↦ ∃ u : OnePoint K ↪ OnePoint L,
    mapsPencil E F u t ∧ mapsPencil G H u s ∧ univ.map u=B

theorem images_equal_sublines
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
    (ef : Nat.card E=Nat.card F) (gh : Nat.card G=Nat.card H) (f : K →+* L) {t s : OnePoint K} (ts : t≠s) :
    acceptedImages E G F H t s=Sublines.blocks f (Equiv.refl _) := by
  classical
  ext B
  simp only [acceptedImages,mem_filter,mem_univ,true_and]
  constructor
  · rintro ⟨u,ut,us,rfl⟩
    obtain ⟨_,_,g,h,rep⟩ := (embedding_two_pencils E G F H ep gp ec gc ts u).mp ⟨ut,us⟩
    have eq : univ.map u=Sublines.subline h (Equiv.refl _) g := by
      unfold Sublines.subline
      rw [map_eq_image]
      exact image_congr fun x _ ↦ rep x
    have hh : Sublines.subline h (Equiv.refl _) g∈Sublines.blocks h (Equiv.refl _) := by simp [Sublines.blocks]
    rw [eq]
    exact (supports_of_order f _).mpr ((supports_of_order h _).mp hh)
  · intro hb
    obtain ⟨g,rfl⟩ : ∃ g : GL (Fin 2) L,B=Sublines.subline f (Equiv.refl _) g := by
      simpa [Sublines.blocks] using hb
    let u := (fieldEmbedding f).trans (MulAction.toPerm g).toEmbedding
    have p := (embedding_two_pencils E G F H ep gp ec gc ts u).mpr ⟨ef,gh,g,f,fun _ ↦ rfl⟩
    refine ⟨u,p.1,p.2,?_⟩
    unfold Sublines.subline
    rw [map_eq_image]
    rfl

theorem image_design_and_count
    (E G : Subfield K) (F H : Subfield L) [Fintype E] [Fintype G] [Fintype F] [Fintype H]
    (ep : E≠⊤) (gp : G≠⊤) (ec : 2<Fintype.card E) (gc : 2<Fintype.card G)
    (ef : Nat.card E=Nat.card F) (gh : Nat.card G=Nat.card H) (f : K →+* L) {t s : OnePoint K} (ts : t≠s) :
    (acceptedImages E G F H t s).IsBlockDesign 3 (Fintype.card K+1) ∧
    (acceptedImages E G F H t s).card*(Fintype.card K+1).choose 3=(Fintype.card L+1).choose 3 := by
  rw [images_equal_sublines E G F H ep gp ec gc ef gh f ts]
  have d := Sublines.blocks_isBlockDesign f (Equiv.refl (OnePoint L))
  exact ⟨d,by simpa only [show Fintype.card (OnePoint L)=Fintype.card L+1 from Fintype.card_option]
    using BlockRefinements.design_size d⟩

#print axioms acceptedImages
#print axioms images_equal_sublines
#print axioms image_design_and_count
end Erdos722.SublineEmbeddings
