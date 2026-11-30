import Green53HeavyColumnImages
import Green53QuotientFrameTransport
import Green53FlipWordOmissions

/-! # A spanning alphabet for a projected basis -/

open scoped Pointwise

open Finset Green53BasisHoles Green53MedianAffineBlocking Green53MedianQuotientThreshold
  Green53ThreeZeroHammingWindow Green53CriticalPairCodimension
namespace Green53GrowingRadiusCodimension
open scoped Classical
local notation "F" => ZMod 2

noncomputable def column_alphabet {n d : ℕ} (Q : Cube n→ₗ[F] Cube d) (g : Frame n) :=
  insert 0 (column_labels Q g)

theorem alphabet_span {n d : ℕ} (Q : Cube n→ₗ[F] Cube d) (onto : Function.Surjective Q)
    (g : Frame n) : Submodule.span F (column_alphabet Q g : Set (Cube d))=⊤ := by
  apply top_unique
  intro w _
  obtain ⟨x,hx⟩ := onto w
  have eqn : combine (read_quotient Q g) (g x)=w := by rw [combine_read]; simpa using hx
  rw [←eqn,combine_apply]
  apply Submodule.sum_mem
  intro j _
  apply Submodule.smul_mem
  apply Submodule.subset_span
  exact mem_insert_of_mem (mem_image.mpr ⟨j,mem_univ _,rfl⟩)

theorem alphabet_lift {n d : ℕ} (Q : Cube n→ₗ[F] Cube d) (g : Frame n) {w : Cube d}
    (hw : w∈column_alphabet Q g) : ∃ j : Option (Fin n),Q (g.symm (flip_word j))=w := by
  rcases mem_insert.mp hw with h|h
  · exact ⟨none,by simp [flip_word,h]⟩
  · obtain ⟨j,_,rfl⟩ := mem_image.mp h
    exact ⟨some j,rfl⟩

end Green53GrowingRadiusCodimension

#print axioms Green53GrowingRadiusCodimension.column_alphabet
#print axioms Green53GrowingRadiusCodimension.alphabet_span
#print axioms Green53GrowingRadiusCodimension.alphabet_lift
