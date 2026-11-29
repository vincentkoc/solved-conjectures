import Green51VerticalCoverCosts

/-! # Translating a fibre to contain zero -/

namespace Green51FibreDefect
open Finset
open scoped Pointwise Classical
variable {G : Type*} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] [DecidableEq G]

theorem normalize {R B : Finset G} (zero : 0 ∈ R) (safe : B+B ⊆ R) :
    ∃ S, Good R S ∧ B.card ≤ S.card ∧ B+B ⊆ S+S := by
  classical
  by_cases h : B.Nonempty
  · obtain ⟨u, hu⟩ := h
    let S := B.image (fun x => x+u)
    have injective : Function.Injective (fun x : G => x+u) := fun _ _ e => add_right_cancel e
    have eq : S+S = B+B := by
      ext z
      constructor
      · rintro hz
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
        obtain ⟨v, hv, rfl⟩ := mem_image.mp ha
        obtain ⟨w, hw, rfl⟩ := mem_image.mp hb
        simpa [add_add_add_comm v u w u, ZModModule.add_self] using add_mem_add hv hw
      · rintro hz
        obtain ⟨a, ha, b, hb, rfl⟩ := mem_add.mp hz
        exact mem_add.mpr ⟨a+u, mem_image_of_mem _ ha, b+u, mem_image_of_mem _ hb, by
          rw [add_add_add_comm, ZModModule.add_self, add_zero]⟩
    exact ⟨S, ⟨mem_image.mpr ⟨u, hu, ZModModule.add_self u⟩, eq ▸ safe⟩,
      (card_image_of_injective _ injective).ge, eq.ge⟩
  · have e := not_nonempty_iff_eq_empty.mp h
    subst B
    refine ⟨{0}, ⟨by simp, ?_⟩, by simp, by simp⟩
    simpa using (singleton_subset_iff.mpr zero)
end Green51FibreDefect

#print axioms Green51FibreDefect.normalize
