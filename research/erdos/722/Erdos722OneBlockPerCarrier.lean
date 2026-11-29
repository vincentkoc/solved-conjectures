import Erdos722SimultaneousIntersectionAssembly

/-! A largest support for independent prescriptions contains exactly one reference block in each carrier. -/
namespace Erdos722.BlockRefinements.Model
open Finset
noncomputable section
variable {V : Type*} [DecidableEq V] {t k m : ℕ} (M : Model V t k m)

theorem one_per_carrier (u : M.Word) (nonempty : M.pattern.Nonempty) :
    ∃ P⊆M.blocks u, P.card=M.master.card ∧ ∀ j : M.master,(P.filter (·⊆j.val)).card=1 := by
  classical
  have has (j : M.master) : (M.table j (u j)).Nonempty := by
    apply card_pos.mp
    rw [M.table_card]
    exact card_pos.mpr nonempty
  choose f hf using has
  have carrier (j l : M.master) (inside : f j⊆l.val) : j=l := by
    have loc :=  (M.table_local j (u j)).1 _ (hf j)
    exact Subtype.ext (unique_carrier M.design (loc.2.symm ▸ M.order)
      j.property l.property loc.1 inside)
  have inj : Function.Injective f := by
    intro j l eq
    apply carrier
    rw [eq]
    exact ((M.table_local l (u l)).1 _ (hf l)).1
  refine ⟨univ.image f,?_,?_,?_⟩
  · intro C hC
    obtain ⟨j,_,rfl⟩ := mem_image.mp hC
    exact M.table_subset_word u j (hf j)
  · simp [card_image_of_injective _ inj]
  · intro j
    have eq : (univ.image f).filter (·⊆j.val) = {f j} := by
      ext C
      constructor
      · intro h
        obtain ⟨hc,inside⟩ := mem_filter.mp h
        obtain ⟨l,_,rfl⟩ := mem_image.mp hc
        exact mem_singleton.mpr (congrArg f (carrier l j inside))
      · intro h
        obtain rfl := mem_singleton.mp h
        exact mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),((M.table_local j (u j)).1 _ (hf j)).1⟩
    rw [eq,card_singleton]

#print axioms one_per_carrier
end
end Erdos722.BlockRefinements.Model
