import Erdos722CleanBlockExtension
import Erdos722ProtectedSubsetRelabelling

/-! Align one more disjoint block while preserving the existing point prescription. -/
namespace Erdos722.PrescribedPacking
open Equiv Finset BlockRefinements
noncomputable section

def induced {v : ℕ} (D : Finset (Finset (Fin v))) (U : Finset (Fin v)) := D.filter (·⊆U)

theorem add_image_block {v : ℕ} {U A B : Finset (Fin v)} (f : Perm (Fin v))
    (dis : Disjoint A U) (clear : Disjoint B (U.map f.toEmbedding)) (size : A.card=B.card) :
    ∃ g : Perm (Fin v), (∀ x∈U,g x=f x) ∧ A.map g.toEmbedding=B := by
  let W := (U.map f.toEmbedding)ᶜ
  have fromA : A.map f.toEmbedding⊆W := by
    intro y hy
    obtain ⟨x,xa,rfl⟩ := mem_map.mp hy
    apply mem_compl.mpr
    intro bad
    obtain ⟨z,zu,eq⟩ := mem_map.mp bad
    exact Finset.disjoint_left.mp dis xa ((f.injective eq) ▸ zu)
  have fromB : B⊆W := fun _ hb => mem_compl.mpr (Finset.disjoint_left.mp clear hb)
  obtain ⟨u,agree,image⟩ := exists_perm_within fromA fromB (by simpa only [card_map] using size)
  have fixed (x : Fin v) (hx : x∈U) : u (f x)=f x :=
    agree _ (fun hc => (mem_compl.mp hc) (mem_map.mpr ⟨x,hx,rfl⟩))
  refine ⟨u*f,fixed,?_⟩
  change A.map (f.toEmbedding.trans u.toEmbedding)=B
  rwa [←map_map]

theorem induced_add {v : ℕ} {D : Finset (Finset (Fin v))} {U B : Finset (Fin v)}
    (mem : B∈D) (clean : ∀ C∈D,C⊆U∪B → C⊆U ∨ C=B) :
    induced D (U∪B)=insert B (induced D U) := by
  ext C
  constructor
  · intro h
    obtain ⟨c,sub⟩ := mem_filter.mp h
    rcases clean C c sub with old|rfl
    · exact mem_insert_of_mem (mem_filter.mpr ⟨c,old⟩)
    · exact mem_insert_self ..
  · intro h
    rcases mem_insert.mp h with rfl|old
    · exact mem_filter.mpr ⟨mem,subset_union_right⟩
    · obtain ⟨c,sub⟩ := mem_filter.mp old
      exact mem_filter.mpr ⟨c,sub.trans subset_union_left⟩

theorem induced_add_disjoint {v : ℕ} {D : Finset (Finset (Fin v))} {U B : Finset (Fin v)}
    (pair : Set.Pairwise (induced D U : Set (Finset (Fin v))) Disjoint) (apart : Disjoint B U) :
    Set.Pairwise (↑(insert B (induced D U)) : Set (Finset (Fin v))) Disjoint := by
  intro C hc A ha ne
  rcases mem_insert.mp hc with rfl|c <;> rcases mem_insert.mp ha with rfl|a
  · exact (ne rfl).elim
  · exact apart.mono_right (mem_filter.mp a).2
  · exact (apart.mono_right (mem_filter.mp c).2).symm
  · exact pair c a ne

#print axioms induced
#print axioms add_image_block
#print axioms induced_add
#print axioms induced_add_disjoint
end
end Erdos722.PrescribedPacking
