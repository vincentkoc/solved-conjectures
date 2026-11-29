import Green53MaskedWalshRows
import Mathlib.Data.Set.Finite.Basic

/-! # Choosing one coordinate from each distinct nonzero restricted row -/

open scoped Pointwise

namespace Green53ExceptionalColumns
open Finset
open scoped Classical

theorem representatives {J A : Type*} [Fintype J] [Zero A] (r : J → A) :
    ∃ S : Finset J, (∀ j∈S, r j≠0) ∧ Set.InjOn r S ∧ ∀ j, r j=0 ∨ ∃ k∈S,r k=r j := by
  classical
  let U := (univ.image r).erase 0
  have cover : Set.SurjOn r {j:J | r j≠0} (↑U : Set A) := by
    intro a ha
    obtain ⟨nz,hi⟩ := mem_erase.mp ha
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact ⟨j,nz,rfl⟩
  obtain ⟨S,sub,inj,image⟩ := exists_subset_injOn_image_eq_of_surjOn _ U cover
  refine ⟨S,fun j hj => sub hj,inj,fun j => ?_⟩
  by_cases z:r j=0
  · exact Or.inl z
  · right
    have hit : r j∈U := mem_erase.mpr ⟨z,mem_image_of_mem r (mem_univ j)⟩
    rw [←image] at hit
    exact mem_image.mp hit
end Green53ExceptionalColumns

#print axioms Green53ExceptionalColumns.representatives
