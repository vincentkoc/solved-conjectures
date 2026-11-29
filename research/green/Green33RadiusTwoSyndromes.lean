import Green33BinaryRainbowSpread

/-! The columns of a binary parity-check matrix have covering radius at most
two precisely when adjoining zero covers every nonzero syndrome by a pair. -/

open Finset
open scoped Classical

namespace Green33BinaryDirections

variable {H : Type*} [AddCommGroup H] [DecidableEq H]

def RadiusAtMostTwo (C : Finset H) : Prop :=
  ∀ z : H, z=0 ∨ z∈C ∨ ∃ a∈C,∃ b∈C,a≠b ∧ a+b=z

theorem columns_iff (C : Finset H) : RadiusAtMostTwo C ↔ CoversNonzero (insert 0 C) := by
  constructor
  · intro cov z nz
    rcases cov z with eq|singleton|pair
    · contradiction
    · exact ⟨0,by simp,z,mem_insert_of_mem singleton,Ne.symm nz,zero_add _⟩
    obtain ⟨a,ha,b,hb,ne,hs⟩ := pair
    exact ⟨a,mem_insert_of_mem ha,b,mem_insert_of_mem hb,ne,hs⟩
  · intro cov z
    by_cases nz : z=0
    · exact Or.inl nz
    right
    obtain ⟨a,ha,b,hb,ne,hs⟩ := cov z nz
    rcases mem_insert.mp ha with rfl|ha
    · simp only [zero_add] at hs
      exact Or.inl (hs ▸ (mem_insert.mp hb).resolve_left (Ne.symm ne))
    rcases mem_insert.mp hb with rfl|hb
    · left
      simp only [add_zero] at hs
      exact hs ▸ ha
    exact Or.inr ⟨a,ha,b,hb,ne,hs⟩

/-- Translate a binary basis to contain zero before deleting the zero column. -/
theorem columns_of_basis (two : ∀ h : H,h+h=0) {S : Finset H}
    (full : CoversNonzero S) (nonempty : S.Nonempty) :
    ∃ C : Finset H, 0∉C ∧ C.card+1=S.card ∧ RadiusAtMostTwo C := by
  classical
  obtain ⟨u,hu⟩ := nonempty
  let T := S.image (fun a => a+u)
  have zero : 0∈T := mem_image.mpr ⟨u,hu,two u⟩
  have size : T.card=S.card := card_image_of_injective _ (add_left_injective u)
  refine ⟨T.erase 0,by simp,(card_erase_add_one zero).trans size,(columns_iff _).mpr ?_⟩
  rw [insert_erase zero]
  intro z nz
  obtain ⟨a,ha,b,hb,ne,hs⟩ := full z nz
  exact ⟨a+u,mem_image_of_mem _ ha,b+u,mem_image_of_mem _ hb,fun e => ne (add_right_cancel e),
    by rw [add_add_add_comm,two,add_zero,hs]⟩

end Green33BinaryDirections

#print axioms Green33BinaryDirections.columns_iff
#print axioms Green33BinaryDirections.columns_of_basis
