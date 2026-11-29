import Green53BoundedIntegerColumns

/-! # Greedy colouring for coordinate neighbourhoods -/

open scoped Pointwise

namespace Green53SparseFrameReadings
open Finset
open scoped Classical
variable {J : Type*} [Fintype J]

/-- A symmetric finite neighbourhood system with at most D neighbours has a
proper colouring in the first D+1 natural numbers. -/
theorem colour_neighbourhoods (N : J → Finset J) (D : ℕ)
    (size : ∀ j, (N j).card ≤ D) (symm : ∀ j h, h∈N j → j∈N h) :
    ∃ col : J → ℕ, (∀ j, col j < D+1) ∧ ∀ j h, h≠j → h∈N j → col h≠col j := by
  classical
  have extend (U : Finset J) : ∃ col : J → ℕ, (∀ j∈U, col j < D+1) ∧
      ∀ j∈U, ∀ h∈U, h≠j → h∈N j → col h≠col j := by
    induction U using Finset.induction_on with
    | empty => exact ⟨fun _ => 0,by simp,by simp⟩
    | @insert z U hz ih =>
      obtain ⟨c,small,proper⟩ := ih
      let bad := ((N z) ∩ U).image c
      have count : bad.card < (range (D+1)).card := by
        have le : bad.card ≤ D := card_image_le.trans ((card_le_card inter_subset_left).trans (size z))
        simpa using Nat.lt_succ_of_le le
      obtain ⟨new,hr,hb⟩ := exists_mem_notMem_of_card_lt_card count
      have avoid (h : J) (hu : h∈U) (hn : h∈N z) : c h≠new := by
        intro eq
        exact hb (mem_image.mpr ⟨h,mem_inter.mpr ⟨hn,hu⟩,eq⟩)
      refine ⟨fun j => if j=z then new else c j,?_,?_⟩
      · intro j hj
        rcases mem_insert.mp hj with rfl|old
        · simpa using mem_range.mp hr
        · have ne : j≠z := fun e => hz (e ▸ old)
          simpa [ne] using small j old
      · intro j hj h hh ne hn
        rcases mem_insert.mp hj with rfl|jo
        · have ho := (mem_insert.mp hh).resolve_left ne
          simpa [ne] using avoid h ho hn
        · have jz : j≠z := fun e => hz (e ▸ jo)
          rcases mem_insert.mp hh with rfl|ho
          · simpa [jz] using (avoid j jo (symm j _ hn)).symm
          · have hnz : h≠z := fun e => hz (e ▸ ho)
            simpa [hnz,jz] using proper j jo h ho ne hn
  obtain ⟨c,small,proper⟩ := extend univ
  exact ⟨c,fun j => small j (mem_univ _),fun j h => proper j (mem_univ _) h (mem_univ _)⟩
end Green53SparseFrameReadings

#print axioms Green53SparseFrameReadings.colour_neighbourhoods
