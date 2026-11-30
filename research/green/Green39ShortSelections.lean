import Mathlib

/-! # Short selections simultaneously escaping prescribed subsets -/

open Finset Fintype
open scoped Classical

namespace Green39ShortSelections

noncomputable def lists {α : Type*} (T : Finset α) (s : ℕ) : Finset (Fin s → α) :=
  piFinset fun _ => T

theorem lists_card {α : Type*} (T : Finset α) (s : ℕ) : (lists T s).card=T.card^s := by
  simp [lists]

theorem escape {α ι : Type*} (T : Finset α) (I : Finset ι) (B : ι → Finset α) (s : ℕ)
    (cost : ∑ i ∈ I, (B i).card^s < T.card^s) :
    ∃ U ⊆ T, U.card ≤ s ∧ ∀ i ∈ I, ∃ u ∈ U, u ∉ B i := by
  classical
  let bad := I.biUnion fun i => lists (B i) s
  have small : bad.card < (lists T s).card := by
    rw [lists_card]
    apply lt_of_le_of_lt card_biUnion_le
    simpa only [lists_card] using cost
  obtain ⟨f,hf,hb⟩ : ∃ f ∈ lists T s, f ∉ bad := by
    by_contra! all
    exact small.not_ge (card_le_card all)
  refine ⟨univ.image f,?_,card_image_le.trans (by simp),?_⟩
  · intro t ht
    obtain ⟨j,_,rfl⟩ := mem_image.mp ht
    exact mem_piFinset.mp hf j
  · intro i hi
    by_contra! all
    apply hb
    apply mem_biUnion.mpr ⟨i,hi,?_⟩
    exact mem_piFinset.mpr fun j => all _ (mem_image_of_mem f (mem_univ j))

#print axioms escape

end Green39ShortSelections
