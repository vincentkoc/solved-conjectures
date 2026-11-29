import Green33SidonCoreFinite

/-! Counting the pure and mixed pairs available to a basis containing a Sidon subset. -/
namespace Green33SidonCore
open Finset
open scoped Pointwise

variable {G : Type*} [AddCommGroup G] [DecidableEq G] [Fintype G]

/-- The error counts incidences of outside differences with missing Sidon
differences. The pair counts concern the actual sumset with diagonal pairs. -/
theorem mixed_certificate (A I : Finset G) (si : IsSidon (I : Set G)) (sub : I⊆A) :
    let U := A\I
    ∃ e : ℕ, 2*(A+A).card≤I.card^2+I.card+U.card*I.card+e+U.card^2+U.card ∧
      e^2≤(I-I)ᶜ.card*(U.card*I.card+U.card^2) := by
  dsimp only
  let U := A\I
  obtain ⟨e,fresh,bnd⟩ := Green33SidonLayerRepairs.fresh_mixed_bound U I si
  refine ⟨e,?_,bnd⟩
  have full : I∪U=A := union_sdiff_of_subset sub
  have partition : A+A⊆((I+I)∪((U+I)\(I+I)))∪(U+U) := by
    intro z hz
    by_cases old : z∈I+I
    · exact mem_union_left _ (mem_union_left _ old)
    obtain ⟨a,ha,b,hb,eq⟩ := mem_add.mp hz
    rw [←full] at ha hb
    rcases mem_union.mp ha with ia|ua <;> rcases mem_union.mp hb with ib|ub
    · exact (old (mem_add.mpr ⟨a,ia,b,ib,eq⟩)).elim
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr
        ⟨mem_add.mpr ⟨b,ub,a,ia,(add_comm _ _).trans eq⟩,old⟩))
    · exact mem_union_left _ (mem_union_right _ (mem_sdiff.mpr ⟨mem_add.mpr ⟨a,ua,b,ib,eq⟩,old⟩))
    · exact mem_union_right _ (mem_add.mpr ⟨a,ua,b,ub,eq⟩)
  have fit := (card_le_card partition).trans (card_union_le ..)
  have mix := card_union_le (I+I) ((U+I)\(I+I))
  have bi := Green33SidonLayerRepairs.sum_upper I
  have bu := Green33SidonLayerRepairs.sum_upper U
  change _≤I.card^2+I.card+U.card*I.card+e+U.card^2+U.card
  omega

#print axioms mixed_certificate
end Green33SidonCore
