import Erdos722ConditionalSubsetCounts

/-! Count possible images of the unfixed part of a block under a prescribed point map. -/
namespace Erdos722.PrescribedPacking
open Equiv Finset BlockRefinements
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

def extensions (U : Finset X) (f : Perm X) : Finset (Perm X) := by
  classical
  exact univ.filter fun g => ∀ x∈U,g x=f x

theorem mem_extensions {U : Finset X} {f g : Perm X} :
    g∈extensions U f ↔ ∀ x∈U,g x=f x := by classical simp [extensions]

theorem extension_self (U : Finset X) (f : Perm X) : f∈extensions U f :=
  mem_extensions.mpr fun _ _ => rfl

private theorem stable (U : Finset X) (f u g : Perm X) (fix : ∀ x∉Uᶜ,u x=x) :
    g*u∈extensions U f ↔ g∈extensions U f := by
  have point (x : X) (hx : x∈U) : (g*u) x=g x := by
    rw [Perm.mul_apply,fix x (by simpa only [mem_compl,not_not])]
  simp only [mem_extensions]
  exact ⟨fun h x hx => (point x hx).symm.trans (h x hx),fun h x hx => (point x hx).trans (h x hx)⟩

theorem external_images (U A : Finset X) (f : Perm X) (hA : A⊆Uᶜ) (T : Finset (Finset X)) :
    Uᶜ.card.choose A.card*((extensions U f).filter fun g => A.map g.toEmbedding∈T).card ≤
      (extensions U f).card*T.card := by
  classical
  have h := protected_count hA (extensions U f) (stable U f) T
  rw [h]
  calc
    _ ≤ ∑ _g∈extensions U f,T.card := by
      apply sum_le_sum
      intro g _
      let C := (Uᶜ.powersetCard A.card).filter fun B => B.map g.toEmbedding∈T
      have sub : C.image (fun B => B.map g.toEmbedding)⊆T := by
        intro B hb
        obtain ⟨D,hD,rfl⟩ := mem_image.mp hb
        exact (mem_filter.mp hD).2
      have bound := card_le_card sub
      rwa [card_image_of_injective _ (map_injective g.toEmbedding)] at bound
    _ = _ := by simp

theorem block_extension_hits (U B : Finset X) (f : Perm X) (H : Finset (Finset X)) :
    Uᶜ.card.choose (B\U).card*((extensions U f).filter fun g => B.map g.toEmbedding∈H).card ≤
      (extensions U f).card*(H.filter ((B∩U).map f.toEmbedding⊆·)).card := by
  classical
  let S := (B∩U).map f.toEmbedding
  let K := H.filter (S⊆·)
  let T := K.image (fun C => C\S)
  have sub : (B\U)⊆Uᶜ := by intro x hx; exact mem_compl.mpr (mem_sdiff.mp hx).2
  have same (g : Perm X) (hg : g∈extensions U f) : (B∩U).map g.toEmbedding=S := by
    dsimp only [S]
    rw [map_eq_image,map_eq_image]
    apply image_congr
    intro x hx
    exact mem_extensions.mp hg x (mem_inter.mp hx).2
  have use : ((extensions U f).filter fun g => B.map g.toEmbedding∈H) ⊆
      ((extensions U f).filter fun g => (B\U).map g.toEmbedding∈T) := by
    intro g hg
    obtain ⟨gg,hit⟩ := mem_filter.mp hg
    refine mem_filter.mpr ⟨gg,mem_image.mpr ⟨B.map g.toEmbedding,mem_filter.mpr ⟨hit,?_⟩,?_⟩⟩
    · rw [←same g gg]
      exact map_subset_map.mpr inter_subset_left
    · rw [←same g gg,←Finset.map_sdiff]
      congr 1
      ext x
      simp only [mem_sdiff,mem_inter]
      tauto
  exact (Nat.mul_le_mul_left _ (card_le_card use)).trans
    ((external_images U _ f sub T).trans (Nat.mul_le_mul_left _ card_image_le))

#print axioms extensions
#print axioms mem_extensions
#print axioms extension_self
#print axioms external_images
#print axioms block_extension_hits
end
end Erdos722.PrescribedPacking
